/***
 * Bitwuzla: Satisfiability Modulo Theories (SMT) solver.
 *
 * Copyright (C) 2023 by the authors listed in the AUTHORS file at
 * https://github.com/bitwuzla/bitwuzla/blob/main/AUTHORS
 *
 * This file is part of Bitwuzla under the MIT license. See COPYING for more
 * information at https://github.com/bitwuzla/bitwuzla/blob/main/COPYING
 */

#include "bv/bitvector.h"
#include "node/node_manager.h"
#include "rewrite/rewriter.h"

namespace bzla {

using namespace node;

namespace {

int32_t
value_priority(const Node& n)
{
  if (n.is_value()) return 0;
  if (n.is_const()) return 1;
  return 2;
}

}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::ARRAY_SELECT_CONST>::_apply(Rewriter& rewriter,
                                                         const Node& node)
{
  (void) rewriter;
  if (node[0].kind() == Kind::CONST_ARRAY)
  {
    return node[0][0];
  }
  return node;
}

template <>
Node
RewriteRule<RewriteRuleKind::ARRAY_SELECT_STORE_EQ>::_apply(Rewriter& rewriter,
                                                            const Node& node)
{
  (void) rewriter;
  if (node[0].kind() == Kind::STORE && node[0][1] == node[1])
  {
    return node[0][2];
  }
  return node;
}

/**
 * Propagate selects over store chains.
 */
template <>
Node
RewriteRule<RewriteRuleKind::ARRAY_PROP_SELECT>::_apply(Rewriter& rewriter,
                                                        const Node& node)
{
  if (!node[1].is_value())
  {
    return node;
  }

  ConstNodeRef array = node[0];
  while (true)
  {
    const Node& store = array;

    if (store.kind() != Kind::STORE || !store[1].is_value())
    {
      if (node[0] != store)
      {
        return rewriter.mk_node(Kind::SELECT, {store, node[1]});
      }
      break;
    }

    if (store[1] == node[1])
    {
      return store[2];
    }

    // Propagate down
    assert(store[1].is_value());
    array = store[0];
  }
  return node;
}

template <>
Node
RewriteRule<RewriteRuleKind::ARRAY_STORE_CONST>::_apply(Rewriter& rewriter,
                                                        const Node& node)
{
  (void) rewriter;
  if (node[0].kind() == Kind::CONST_ARRAY && node[0][0] == node[2])
  {
    return node[0];
  }
  return node;
}

template <>
Node
RewriteRule<RewriteRuleKind::ARRAY_STORE_OVERWRITE>::_apply(Rewriter& rewriter,
                                                            const Node& node)
{
  if (node[0].kind() == Kind::STORE && node[0][1] == node[1])
  {
    return rewriter.mk_node(Kind::STORE, {node[0][0], node[1], node[2]});
  }
  return node;
}

/**
 * Collapse full-coverage constant-index STORE chains into a CONST_ARRAY with
 * sparse STORE overrides when the dominant value covers >= 75% of the domain.
 *
 * Uses cached chain depths and amortized backoff so chains of arbitrary length
 * are processed in linear time.
 */
template <>
Node
RewriteRule<RewriteRuleKind::ARRAY_STORE_COLLAPSE>::_apply(Rewriter& rewriter,
                                                           const Node& node)
{
  if (!node[1].is_value() || !node[1].type().is_bv())
  {
    return node;
  }
  uint64_t width = node[1].type().bv_size();
  if (width > 16)
  {
    return node;
  }
  uint32_t domain_size = static_cast<uint32_t>(uint64_t{1} << width);

  auto& info_map      = rewriter.const_store_info();
  uint32_t depth      = 1;
  uint32_t next_check = domain_size;

  const Node& base = node[0];
  if (base.kind() == Kind::STORE && base[1].is_value())
  {
    auto it = info_map.find(base);
    if (it == info_map.end())
    {
      // Populate missing chain entries bottom-up (e.g. after clear_cache).
      std::vector<Node> chain;
      Node cur = base;
      while (cur.kind() == Kind::STORE && cur[1].is_value())
      {
        auto cit = info_map.find(cur);
        if (cit != info_map.end())
        {
          depth      = cit->second.depth;
          next_check = cit->second.next_check;
          break;
        }
        chain.push_back(cur);
        cur = cur[0];
      }
      if (chain.empty() || info_map.find(cur) == info_map.end())
      {
        depth      = 0;
        next_check = domain_size;
      }
      for (auto rit = chain.rbegin(); rit != chain.rend(); ++rit)
      {
        ++depth;
        info_map.emplace(*rit, Rewriter::ConstStoreInfo{depth, next_check});
      }
      ++depth;
    }
    else
    {
      depth      = it->second.depth + 1;
      next_check = it->second.next_check;
    }
  }

  if (depth < next_check)
  {
    info_map.insert_or_assign(node,
                              Rewriter::ConstStoreInfo{depth, next_check});
    return node;
  }

  // Walk from outermost to innermost so outermost writes win.
  std::vector<Node> idx_vals(domain_size);
  std::vector<Node> idx_nodes(domain_size);
  uint32_t covered = 0;

  Node cur = node;
  while (cur.kind() == Kind::STORE && cur[1].is_value())
  {
    uint64_t idx = cur[1].value<BitVector>().to_uint64();
    assert(idx < domain_size);
    if (idx_vals[idx].is_null())
    {
      idx_vals[idx]  = cur[2];
      idx_nodes[idx] = cur[1];
      ++covered;
      if (covered == domain_size)
      {
        break;
      }
    }
    cur = cur[0];
  }

  if (covered < domain_size)
  {
    uint32_t missing = domain_size - covered;
    uint32_t step    = (next_check == domain_size) ? missing : domain_size;
    info_map.insert_or_assign(
        node,
        Rewriter::ConstStoreInfo{depth, depth + std::max<uint32_t>(step, 1)});
    return node;
  }

  std::unordered_map<Node, uint32_t> counts;
  counts.reserve(std::min<uint32_t>(domain_size, 256));
  for (uint32_t i = 0; i < domain_size; ++i)
  {
    ++counts[idx_vals[i]];
  }

  Node v_default;
  uint32_t max_count = 0;
  for (const auto& [val, cnt] : counts)
  {
    if (cnt > max_count
        || (cnt == max_count
            && (value_priority(val) < value_priority(v_default)
                || (value_priority(val) == value_priority(v_default)
                    && val.id() < v_default.id()))))
    {
      v_default = val;
      max_count = cnt;
    }
  }

  uint32_t overrides = domain_size - max_count;
  if (overrides * 4 > domain_size)
  {
    info_map.insert_or_assign(
        node, Rewriter::ConstStoreInfo{depth, depth + domain_size});
    return node;
  }

  NodeManager& nm = rewriter.nm();
  Node arr        = nm.mk_const_array(node.type(), v_default);
  for (uint32_t i = 0; i < domain_size; ++i)
  {
    if (idx_vals[i] != v_default)
    {
      arr = nm.mk_node(Kind::STORE, {arr, idx_nodes[i], idx_vals[i]});
    }
  }
  return arr;
}

}  // namespace bzla
