/***
 * Bitwuzla: Satisfiability Modulo Theories (SMT) solver.
 *
 * Copyright (C) 2022 by the authors listed in the AUTHORS file at
 * https://github.com/bitwuzla/bitwuzla/blob/main/AUTHORS
 *
 * This file is part of Bitwuzla under the MIT license. See COPYING for more
 * information at https://github.com/bitwuzla/bitwuzla/blob/main/COPYING
 */

#include "rewrite/rewrites_bv.h"

#include "bv/bitvector.h"
#include "node/node_kind.h"
#include "node/node_manager.h"
#include "node/node_ref_vector.h"
#include "rewrite/rewrite_utils.h"

namespace bzla {

using namespace node;

namespace {
/** @return True if given node is either a CONSTANT or a VALUE. */
bool
is_const_val(const Node& node)
{
  const Kind& kind = node.kind();
  return kind == Kind::CONSTANT || kind == Kind::VALUE;
}
/** @return True if given node is either a CONSTANT, a VALUE or a BV_EXTRACT. */
bool
is_const_val_extract(const Node& node)
{
  return is_const_val(node) || node.kind() == Kind::BV_EXTRACT;
}
}  // namespace

/* bvadd -------------------------------------------------------------------- */

/**
 * Match special values on either lhs or rhs.
 *
 * match:  (bvadd (_ bv0 N) a) or (bvadd a (_ bv0 N))
 * result: a
 */
namespace {
Node
_rw_bv_add_special_const(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].is_value() && !node[idx1].is_value())
  {
    if (node[idx0].value<BitVector>().is_zero())
    {
      return node[idx1];
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_SPECIAL_CONST>::_apply(Rewriter& rewriter,
                                                           const Node& node)
{
  Node res = _rw_bv_add_special_const(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_add_special_const(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvadd (_ bvX N) (bvadd (_ bvY N) a))
 * result: (bvadd (_ bvZ N) a) with Z = X + Y
 */
namespace {
Node
_rw_bv_add_const(Rewriter& rewriter, const Node& node, size_t idx)
{
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].is_value() && node[idx1].kind() == Kind::BV_ADD)
  {
    assert(node[idx1].num_children() == 2);
    if (node[idx1][0].is_value())
    {
      return rewriter.mk_node(
          Kind::BV_ADD,
          {rewriter.mk_node(Kind::BV_ADD, {node[idx0], node[idx1][0]}),
           node[idx1][1]});
    }
    else if (node[idx1][1].is_value())
    {
      return rewriter.mk_node(
          Kind::BV_ADD,
          {rewriter.mk_node(Kind::BV_ADD, {node[idx0], node[idx1][1]}),
           node[idx1][0]});
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_CONST>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  Node res = _rw_bv_add_const(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_add_const(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvadd a b) with a and b of bit-width 1
 * result: (bvxor a b)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_BV1>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].type().bv_size() == 1)
  {
    return rewriter.mk_node(Kind::BV_XOR, {node[0], node[1]});
  }
  return node;
}

/**
 * match:  (bvadd a a)
 * result: (bvmul a (_ bv2 N))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_SAME>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0] == node[1])
  {
    uint64_t size = node[0].type().bv_size();
    if (size > 1)
    {
      return rewriter.mk_node(
          Kind::BV_MUL,
          {node[0], rewriter.nm().mk_value(BitVector::from_ui(size, 2))});
    }
    return rewriter.nm().mk_value(BitVector::mk_zero(size));
  }
  return node;
}

/**
 * match:  (bvadd a (bvnot a))
 * result: (bvnot (_ bv0 N))
 */
namespace {
Node
_rw_bv_add_not(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (rewrite::utils::is_inverted_of(node[idx0], node[idx1]))
  {
    return rewriter.nm().mk_value(BitVector::mk_ones(node[0].type().bv_size()));
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_NOT>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  Node res = _rw_bv_add_not(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_add_not(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvadd a (bvneg a)) or (bvadd (bvneg a) a)
 * result: 0
 */
namespace {
Node
_rw_bv_add_neg(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  Node neg0;
  if (rewriter.is_bv_neg(node[idx1], neg0))
  {
    if (node[idx0] == neg0)
    {
      return rewriter.nm().mk_value(
          BitVector::mk_zero(node[0].type().bv_size()));
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_NEG>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  Node res = _rw_bv_add_neg(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_add_neg(rewriter, node, 1);
  }
  return res;
}

/**
 * We have for a / b that a = n * b + r (a - n * b = r), and thus for
 * a - ((a / b) * b) = a % b with (a / b) = n .
 * match:  (bvadd a (bvneg (bvmul (bvudiv a b) b)))
 *         (bvadd a (bvmul (bvneg (bvudiv a b)) b)))
 *         (bvadd a (bvmul (bvudiv a b)) (bvneg b))))
 * result: (bvurem a b)
 */
namespace {
Node
_rw_bv_add_urem(Rewriter& rewriter, const Node& node, size_t idx)
{
  size_t idx0      = idx;
  size_t idx1      = 1 - idx;
  const Node *udiv = nullptr, *b = nullptr;
  const Node& a = node[idx1];
  // (bvadd a (bvneg (bvmul (bvudiv a b) b)))
  Node neg0;
  if (rewriter.is_bv_neg(node[idx0], neg0))
  {
    const Node& mul = neg0;
    if (mul.kind() == Kind::BV_MUL)
    {
      if (mul[0].kind() == Kind::BV_UDIV)
      {
        udiv = &mul[0];
        b    = &mul[1];
      }
      if (mul[1].kind() == Kind::BV_UDIV)
      {
        udiv = &mul[1];
        b    = &mul[0];
      }
    }
  }
  // (bvadd a (bvmul (bvneg (bvudiv a b)) b)))
  // (bvadd a (bvmul (bvudiv a b)) (bvneg b))))
  else if (node[idx0].kind() == Kind::BV_MUL)
  {
    const Node& mul = node[idx0];
    if (rewriter.is_bv_neg(mul[0], neg0) && neg0.kind() == Kind::BV_UDIV)
    {
      udiv = &neg0;
      b    = &mul[1];
    }
    else if (rewriter.is_bv_neg(mul[1], neg0) && neg0.kind() == Kind::BV_UDIV)
    {
      udiv = &neg0;
      b    = &mul[0];
    }
    else if (mul[0].kind() == Kind::BV_UDIV && rewriter.is_bv_neg(mul[1], neg0))
    {
      udiv = &mul[0];
      b    = &neg0;
    }
    else if (mul[1].kind() == Kind::BV_UDIV && rewriter.is_bv_neg(mul[0], neg0))
    {
      udiv = &mul[1];
      b    = &neg0;
    }
  }
  if (udiv && b && (*udiv)[0] == a && (*udiv)[1] == *b)
  {
    return rewriter.mk_node(Kind::BV_UREM, {a, *b});
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_UREM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  Node res = _rw_bv_add_urem(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_add_urem(rewriter, node, 1);
  }
  return res;
}

/**
 * We have for a s/ b that a = n * b + r (a - n * b = r), and thus for
 * a - ((a s/ b) * b) = a s% b with (a s/ b) = n .
 * match:  (bvadd a (bvneg (bvmul b (bvsdiv a b))))
 *         (bvadd a (bvmul (bvneg b) (bvsdiv a b)))
 *         (bvadd a (bvmul b (bvneg (bvsdiv a b))))
 * result: (bvsrem a b)
 *
 * Note: Contrary to BV_ADD_UREM, we cannot match the above patterns
 *       syntactically since bvsdiv is eliminated during rewriting
 *       (BV_SDIV_ELIM), i.e., we have to match its eliminated form (and
 *       construct the eliminated form of the result, see BV_SREM_ELIM).
 *       Instead of matching the eliminated form of (bvsdiv a b) syntactically,
 *       which requires updating this rule whenever the elimination of bvsdiv
 *       changes, we determine candidates for dividend a and divisor b from the
 *       multiplication and then confirm the match by comparing against the
 *       rewritten form of (bvsdiv a b). We only match the eliminated form
 *       syntactically as a cheap filter to guard this comparison, never to
 *       determine the match. Analogously, we construct the result as
 *       (bvsrem a b) and leave its elimination to the rewriter. Note that bvneg
 *       is eliminated (BV_NEG_ELIM), which is handled by Rewriter::is_bv_neg().
 */
namespace {
/**
 * Determine if `sdiv` is the rewritten form of (bvsdiv a b), and if so, return
 * the rewritten form of (bvsrem a b). Returns a null node on mismatch.
 */
Node
_rw_bv_add_srem_sdiv(Rewriter& rewriter,
                     const Node& a,
                     const Node& b,
                     const Node& sdiv)
{
  if (b.is_value())
  {
    const BitVector& bv = b.value<BitVector>();
    if (bv.is_power_of_two() && !bv.is_one() && !bv.is_min_signed())
    {
      return Node();
    }
  }
  // The eliminated (bvsdiv a b) is an ite that negates the quotient of the
  // absolute values of its operands iff their signs differ, i.e., it is of the
  // form (ite c q (bvneg q)). If the signs are already known, it is rewritten
  // to a bvudiv term over the absolute values of the operands, which we do not
  // match here (BV_ADD_UREM only matches bvudiv terms over a and b).
  Node sdiv_inner;
  if (sdiv.kind() != Kind::ITE
      && !(rewriter.is_bv_neg(sdiv, sdiv_inner)
           && sdiv_inner.kind() == Kind::ITE))
  {
    return Node();
  }
  // Matching this shape first avoids constructing (bvsdiv a b) for candidates
  // that cannot match.
  const Node& ite = sdiv.kind() == Kind::ITE ? sdiv : sdiv_inner;
  Node quot;
  if ((!rewriter.is_bv_neg(ite[1], quot) || quot != ite[2])
      && (!rewriter.is_bv_neg(ite[2], quot) || quot != ite[1]))
  {
    return Node();
  }
  if (rewriter.mk_node(Kind::BV_SDIV, {a, b}) != sdiv)
  {
    return Node();
  }
  return rewriter.mk_node(Kind::BV_SREM, {a, b});
}

Node
_rw_bv_add_srem(Rewriter& rewriter, const Node& node, size_t idx)
{
  const Node& a = node[1 - idx];
  // (bvadd a (bvneg (bvmul b (bvsdiv a b))))
  Node mul;
  bool neg_mul = rewriter.is_bv_neg(node[idx], mul);
  if (!neg_mul)
  {
    mul = node[idx];
  }
  if (mul.kind() != Kind::BV_MUL)
  {
    // Handle (bvadd a (bvadd c (bvmul c (bvnot sdiv)))) == (bvadd a (bvmul (-c) sdiv))
    if (!neg_mul && node[idx].kind() == Kind::BV_ADD)
    {
      const Node& ad = node[idx];
      for (size_t k = 0; k < 2; ++k)
      {
        if (ad[k].is_value() && ad[1 - k].kind() == Kind::BV_MUL)
        {
          const Node& c = ad[k];
          const Node& m = ad[1 - k];
          const Node* inv_s = nullptr;
          if (m[0] == c && m[1].is_inverted()) inv_s = &m[1];
          else if (m[1] == c && m[0].is_inverted()) inv_s = &m[0];
          if (inv_s != nullptr)
          {
            Node res = _rw_bv_add_srem_sdiv(rewriter, a, c, (*inv_s)[0]);
            if (!res.is_null()) return res;
          }
        }
      }
    }
    return node;
  }

  for (size_t i = 0; i < 2; ++i)
  {
    // Candidate for the (possibly negated) divisor b.
    const Node& m = mul[i];
    // Candidate for the (possibly negated) eliminated (bvsdiv a b).
    const Node& s = mul[1 - i];

    Node res;
    if (neg_mul)
    {
      // (bvadd a (bvneg (bvmul b (bvsdiv a b))))
      res = _rw_bv_add_srem_sdiv(rewriter, a, m, s);
    }
    else
    {
      // (bvadd a (bvmul (bvneg b) (bvsdiv a b))), the negation of a value
      // divisor is folded into a value.
      Node b;
      if (m.is_value())
      {
        b = rewriter.nm().mk_value(m.value<BitVector>().bvneg());
      }
      else
      {
        rewriter.is_bv_neg(m, b);
      }
      if (!b.is_null())
      {
        res = _rw_bv_add_srem_sdiv(rewriter, a, b, s);
      }
      if (res.is_null())
      {
        // (bvadd a (bvmul b (bvneg (bvsdiv a b))))
        Node sdiv;
        if (rewriter.is_bv_neg(s, sdiv))
        {
          res = _rw_bv_add_srem_sdiv(rewriter, a, m, sdiv);
        }
      }
    }
    if (!res.is_null())
    {
      return res;
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_SREM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  Node res = _rw_bv_add_srem(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_add_srem(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvadd (ite c a b) (ite c a d))
 * result: (ite c (bvadd a a) (bvadd b d))
 *
 * match:  (bvadd (ite c a b) (ite c c b))
 * result: (ite c (bvadd b b) (bvadd a c))
 *
 * match:  (bvadd (bvnot (ite c a b)) (bvnot (ite c a d)))
 * result: (ite c (bvadd (bvnot a) (bvnot a)) (bvadd (bvnot b) (bvnot d)))
 *
 * match:  (bvadd (bvnot (ite c a b)) (bvnot (ite c c b)))
 * result: (ite c (bvadd (bvnot b) (bvnot b)) (bvadd (bvnot a) (bvnot c)))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_ITE1>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  bool inverted     = node[0].is_inverted() && node[1].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];
  const Node& node1 = inverted ? node[1][0] : node[1];
  if (node0.kind() == Kind::ITE && node1.kind() == Kind::ITE
      && node0[0] == node1[0] && (node0[1] == node1[1] || node0[2] == node1[2]))
  {
    return rewriter.mk_node(
        Kind::ITE,
        {node0[0],
         rewriter.mk_node(Kind::BV_ADD,
                          {rewriter.invert_node_if(inverted, node0[1]),
                           rewriter.invert_node_if(inverted, node1[1])}),
         rewriter.mk_node(Kind::BV_ADD,
                          {rewriter.invert_node_if(inverted, node0[2]),
                           rewriter.invert_node_if(inverted, node1[2])})});
  }
  return node;
}

/**
 * match:  (bvadd a (ite c 0 e)) or (bvadd a (ite c t 0))
 * result: (ite c a (bvadd e a)) or (ite c (bvadd t a) a)
 */
namespace {
Node
_rw_bv_add_ite2(Rewriter& rewriter, const Node& node, size_t idx)
{
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].kind() == Kind::ITE
      && ((node[idx0][1].is_value()
           && node[idx0][1].value<BitVector>().is_zero())
          || (node[idx0][2].is_value()
              && node[idx0][2].value<BitVector>().is_zero())))
  {
    return rewriter.mk_node(
        Kind::ITE,
        {node[idx0][0],
         rewriter.mk_node(Kind::BV_ADD, {node[idx0][1], node[idx1]}),
         rewriter.mk_node(Kind::BV_ADD, {node[idx0][2], node[idx1]})});
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_ITE2>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  Node res = _rw_bv_add_ite2(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_add_ite2(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvadd a (bvshl b a))
 * result: (bvor a (bvshl b a))
 */
namespace {
Node
_rw_bv_add_shl(Rewriter& rewriter, const Node& node, size_t idx)
{
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx1].kind() == Kind::BV_SHL && node[idx1][1] == node[idx0])
  {
    return rewriter.mk_node(Kind::BV_OR, {node[idx0], node[idx1]});
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_SHL>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  Node res = _rw_bv_add_shl(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_add_shl(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvneg (bvadd a (bvmul a b))
 * result: (bvmul a (bvnot b))
 */
namespace {
Node
_rw_bv_add_neg_mul(Rewriter& rewriter, const Node& node, size_t idx)
{
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  Node neg0;
  if (rewriter.is_bv_neg(node, neg0) && neg0.kind() == Kind::BV_ADD
      && neg0[idx1].kind() == Kind::BV_MUL)
  {
    if (neg0[idx1][0] == neg0[idx0])
    {
      return rewriter.mk_node(
          Kind::BV_MUL, {neg0[idx0], rewriter.invert_node(neg0[idx1][1])});
    }
    if (neg0[idx1][1] == neg0[idx0])
    {
      return rewriter.mk_node(
          Kind::BV_MUL, {neg0[idx0], rewriter.invert_node(neg0[idx1][0])});
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_NEG_MUL>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  Node res = _rw_bv_add_neg_mul(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_add_neg_mul(rewriter, node, 1);
  }
  return res;
}

/* bvand -------------------------------------------------------------------- */

/**
 * Match special values on either lhs or rhs.
 *
 * match:  (bvand (_ bv0 N) a) or (bvand a (_ bv0 N))
 * result: (_ bv0 N)
 *
 * match:  (bvand (bvnot (_ bv0 N)) a) or (bvand a (bvnot (_ bv0 N)))
 * result: a
 */
namespace {
Node
_rw_bv_and_special_const(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0             = idx;
  size_t idx1             = 1 - idx;
  if (node[idx0].is_value() && !node[idx1].is_value())
  {
    const BitVector& value0 = node[idx0].value<BitVector>();
    if (value0.is_zero())
    {
      return rewriter.nm().mk_value(BitVector::mk_zero(value0.size()));
    }
    if (value0.is_ones())
    {
      return node[idx1];
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_SPECIAL_CONST>::_apply(Rewriter& rewriter,
                                                           const Node& node)
{
  Node res = _rw_bv_and_special_const(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_special_const(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvand (_ bvX N) (bvand (_ bvY N) a))
 * result: (bvand (_ bvZ N) a) with Z = X & Y
 */
namespace {
Node
_rw_bv_and_const(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].is_value() && node[idx1].kind() == Kind::BV_AND)
  {
    if (node[idx1][0].is_value())
    {
      BitVector z =
          node[idx0].value<BitVector>().bvand(node[idx1][0].value<BitVector>());
      return rewriter.mk_node(Kind::BV_AND,
                              {rewriter.nm().mk_value(z), node[idx1][1]});
    }
    if (node[idx1][1].is_value())
    {
      BitVector z =
          node[idx0].value<BitVector>().bvand(node[idx1][1].value<BitVector>());
      return rewriter.mk_node(Kind::BV_AND,
                              {rewriter.nm().mk_value(z), node[idx1][0]});
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_CONST>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  Node res = _rw_bv_and_const(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_const(rewriter, node, 1);
  }
  return res;
}

/**
 * match;  (bvand a a)
 * result: a
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_IDEM1>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (node[0] == node[1])
  {
    return node[0];
  }
  return node;
}

/**
 * match;  (bvand (bvand a b) (bvand a c))
 * result: (bvand (bvand a b) c)
 */
namespace {
Node
_rw_bv_and_idem2(Rewriter& rewriter, const Node& node, size_t idx)
{
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].kind() == Kind::BV_AND && node[idx1].kind() == Kind::BV_AND)
  {
    if (node[idx0][0] == node[idx1][0] || node[idx0][1] == node[idx1][0])
    {
      return rewriter.mk_node(Kind::BV_AND, {node[idx0], node[idx1][1]});
    }
    if (node[idx0][0] == node[idx1][1] || node[idx0][1] == node[idx1][1])
    {
      return rewriter.mk_node(Kind::BV_AND, {node[idx0], node[idx1][0]});
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_IDEM2>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  Node res = _rw_bv_and_idem2(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_idem2(rewriter, node, 1);
  }
  return res;
}

/**
 * match;  (bvand a (bvand a b))
 * result: (bvand a b)
 */
namespace {
Node
_rw_bv_and_idem3(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].kind() == Kind::BV_AND
      && (node[idx0][0] == node[idx1] || node[idx0][1] == node[idx1]))
  {
    return node[idx0];
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_IDEM3>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  Node res = _rw_bv_and_idem3(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_idem3(rewriter, node, 1);
  }
  return res;
}

/**
 * match;  (bvand a (bvnot a))
 * result: (_ bv0 N)
 */
namespace {
Node
_rw_bv_and_contra1(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (rewrite::utils::is_inverted_of(node[idx0], node[idx1]))
  {
    return rewriter.nm().mk_value(
        BitVector::mk_zero(node[idx0].type().bv_size()));
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_CONTRA1>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  Node res = _rw_bv_and_contra1(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_contra1(rewriter, node, 1);
  }
  return res;
}

/**
 * match;  (bvand (bvand a b) (bvand (bvnot a) c))
 * result: (_ bv0 N)
 */
namespace {
Node
_rw_bv_and_contra2(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].kind() == Kind::BV_AND && node[idx1].kind() == Kind::BV_AND)
  {
    if (rewrite::utils::is_inverted_of(node[idx0][0], node[idx1][0])
        || rewrite::utils::is_inverted_of(node[idx0][0], node[idx1][1])
        || rewrite::utils::is_inverted_of(node[idx0][1], node[idx1][0])
        || rewrite::utils::is_inverted_of(node[idx0][1], node[idx1][1]))
    {
      return rewriter.nm().mk_value(
          BitVector::mk_zero(node[idx0].type().bv_size()));
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_CONTRA2>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  Node res = _rw_bv_and_contra2(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_contra2(rewriter, node, 1);
  }
  return res;
}

/**
 * match;  (bvand a (bvand (bvnot a) b))
 * result: (_ bv0 N)
 */
namespace {
Node
_rw_bv_and_contra3(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].kind() == Kind::BV_AND)
  {
    if (rewrite::utils::is_inverted_of(node[idx0][0], node[idx1])
        || rewrite::utils::is_inverted_of(node[idx0][1], node[idx1]))
    {
      return rewriter.nm().mk_value(
          BitVector::mk_zero(node[idx0].type().bv_size()));
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_CONTRA3>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  Node res = _rw_bv_and_contra3(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_contra3(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvand (bvnot (bvand a b)) (bvnot (bvand a (bvnot b))))
 *         (bvand (bvnot (bvand a b)) (bvnot (bvand (bvnot b) a)))
 * result: (bvnot a)
 */
namespace {
Node
_rw_bv_and_resol1(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].is_inverted() && node[idx0][0].kind() == Kind::BV_AND
      && node[idx1].is_inverted() && node[idx1][0].kind() == Kind::BV_AND)
  {
    const Node& n0 = node[idx0][0];
    const Node& n1 = node[idx1][0];
    if ((n0[0] == n1[0] && rewrite::utils::is_inverted_of(n0[1], n1[1]))
        || (n0[0] == n1[1] && rewrite::utils::is_inverted_of(n0[1], n1[0])))
    {
      return rewriter.invert_node(n0[0]);
    }
    if ((n0[1] == n1[0] && rewrite::utils::is_inverted_of(n0[0], n1[1]))
        || (n0[1] == n1[1] && rewrite::utils::is_inverted_of(n0[0], n1[0])))
    {
      return rewriter.invert_node(n0[1]);
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_RESOL1>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  Node res = _rw_bv_and_resol1(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_resol1(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvand (bvand a b) (bvor a c))
 * result: (bvand a b)
 */
namespace {
Node
_rw_bv_and_subsum1(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  Node or0, or1;
  if (node[idx0].kind() == Kind::BV_AND
      && rewriter.is_bv_or(node[idx1], or0, or1))
  {
    if (node[idx0][0] == or0 || node[idx0][0] == or1 || node[idx0][1] == or0
        || node[idx0][1] == or1)
    {
      return node[idx0];
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_SUBSUM1>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  Node res = _rw_bv_and_subsum1(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_subsum1(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvand (bvor a b) a)
 * result: a
 */
namespace {
Node
_rw_bv_and_subsum2(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  Node or0, or1;
  if (rewriter.is_bv_or(node[idx1], or0, or1))
  {
    if (node[idx0] == or0 || node[idx0] == or1)
    {
      return node[idx0];
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_SUBSUM2>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  Node res = _rw_bv_and_subsum2(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_subsum2(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvand (bvand a b) (bvnot (bvand a c)))
 * result: (bvand((bvand a b) (bvnot c))
 */
namespace {
Node
_rw_bv_and_not_and1(Rewriter& rewriter, const Node& node, size_t idx)
{
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].kind() == Kind::BV_AND && node[idx1].is_inverted()
      && node[idx1][0].kind() == Kind::BV_AND)
  {
    if (node[idx0][0] == node[idx1][0][0] || node[idx0][1] == node[idx1][0][0])
    {
      return rewriter.mk_node(
          Kind::BV_AND, {node[idx0], rewriter.invert_node(node[idx1][0][1])});
    }
    if (node[idx0][0] == node[idx1][0][1] || node[idx0][1] == node[idx1][0][1])
    {
      return rewriter.mk_node(
          Kind::BV_AND, {node[idx0], rewriter.invert_node(node[idx1][0][0])});
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_NOT_AND1>::_apply(Rewriter& rewriter,
                                                      const Node& node)
{
  Node res = _rw_bv_and_not_and1(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_not_and1(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvand a (bvnot (bvand a b)))
 * result: (bvand a (bvnot b))
 */
namespace {
Node
_rw_bv_and_not_and2(Rewriter& rewriter, const Node& node, size_t idx)
{
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx1].is_inverted() && node[idx1][0].kind() == Kind::BV_AND)
  {
    if (node[idx0] == node[idx1][0][0])
    {
      return rewriter.mk_node(
          Kind::BV_AND, {node[idx0], rewriter.invert_node(node[idx1][0][1])});
    }
    if (node[idx0] == node[idx1][0][1])
    {
      return rewriter.mk_node(
          Kind::BV_AND, {node[idx0], rewriter.invert_node(node[idx1][0][0])});
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_NOT_AND2>::_apply(Rewriter& rewriter,
                                                      const Node& node)
{
  Node res = _rw_bv_and_not_and2(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_not_and2(rewriter, node, 1);
  }
  return res;
}

/*
 * match:  (bvand
 *           (bvconcat (_ bv0 m) a_[n])
 *           (bvconcat b_[m] (_ bv0 n)))
 * result: (_ bv0 (m+n))
 *
 * match:  (bvand
 *           (bvconcat (_ bv0 m) a_[n])
 *           (bvconcat b_[m] (bvnot (_ bv0 n))))
 * result: (bvconcat (_ bv0 m) a_[n])
 *
 * match:  (bvand
 *            (bvconcat (bvnot (_ bv0 m)) a_[n])
 *            (bvconcat b_[m] (bvnot (_ bv0 n))))
 * result: (bvconcat a b)
 */
namespace {
Node
_rw_bv_and_concat(Rewriter& rewriter, const Node& node, size_t idx)
{
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;

  if (node[idx0].kind() == Kind::BV_CONCAT
      && node[idx1].kind() == Kind::BV_CONCAT
      && node[idx0][0].type() == node[idx1][0].type()
      && node[idx0][0].is_value() && node[idx1][1].is_value())
  {
    const BitVector& val00 = node[idx0][0].value<BitVector>();
    const BitVector& val11 = node[idx1][1].value<BitVector>();
    if (val00.is_zero())
    {
      if (val11.is_zero())
      {
        return rewriter.nm().mk_value(
            BitVector::mk_zero(node.type().bv_size()));
      }
      if (val11.is_ones())
      {
        return node[idx0];
      }
    }
    if (val00.is_ones() && val11.is_ones())
    {
      return rewriter.mk_node(Kind::BV_CONCAT, {node[idx1][0], node[idx0][1]});
    }
  }
  else if (node[idx0].kind() == Kind::BV_NOT
           && node[idx0][0].kind() == Kind::BV_CONCAT
           && node[idx1].kind() == Kind::BV_NOT
           && node[idx1][0].kind() == Kind::BV_CONCAT
           && node[idx0][0][0].type() == node[idx1][0][0].type()
           && node[idx0][0][0].is_value() && node[idx1][0][1].is_value())
  {
    const BitVector& val00 = node[idx0][0][0].value<BitVector>();
    const BitVector& val11 = node[idx1][0][1].value<BitVector>();
    Node res;

    if (val00.is_ones())
    {
      if (val11.is_ones())
      {
        return rewriter.nm().mk_value(
            BitVector::mk_zero(node.type().bv_size()));
      }
      if (val11.is_zero())
      {
        res = node[idx0][0];
      }
    }
    else if (val00.is_zero() && val11.is_zero())
    {
      res = rewriter.mk_node(Kind::BV_CONCAT,
                             {node[idx1][0][0], node[idx0][0][1]});
    }

    if (!res.is_null())
    {
      return rewriter.mk_node(Kind::BV_NOT, {res});
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_CONCAT>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  Node res = _rw_bv_and_concat(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_and_concat(rewriter, node, 1);
  }
  return res;
}

/* match:  (bvand a (bvxor a b))
 * result: (bvand a (bvnot b))
 *
 * match:  (bvand (bvnot a) (bvxor a b))
 * result: (bvand (bvnot a) b)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_XOR>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  for (size_t i = 0; i < 2; ++i)
  {
    if (node[i].kind() == Kind::BV_XOR)
    {
      const Node& a    = node[1 - i];
      const Node& _xor = node[i];
      if (a == _xor[0])
      {
        return rewriter.mk_node(Kind::BV_AND,
                                {a, rewriter.invert_node(_xor[1])});
      }
      else if (a == _xor[1])
      {
        return rewriter.mk_node(Kind::BV_AND,
                                {a, rewriter.invert_node(_xor[0])});
      }
      else if (a == rewriter.invert_node(_xor[0]))
      {
        return rewriter.mk_node(Kind::BV_AND, {a, _xor[1]});
      }
      else if (a == rewriter.invert_node(_xor[1]))
      {
        return rewriter.mk_node(Kind::BV_AND, {a, _xor[0]});
      }
    }
  }
  return node;
}

/* match:  (bvand a (bvxnor a b))
 * result: (bvand a b)
 *
 * match:  (bvand (bvnot a) (bvxnor a b))
 * result: (bvand (bvnot a) (bvnot b))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_XNOR>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  for (size_t i = 0; i < 2; ++i)
  {
    if (node[i].kind() == Kind::BV_NOT && node[i][0].kind() == Kind::BV_XOR)
    {
      const Node& a    = node[1 - i];
      const Node& _xor = node[i][0];
      if (a == _xor[0])
      {
        return rewriter.mk_node(Kind::BV_AND, {a, _xor[1]});
      }
      else if (a == _xor[1])
      {
        return rewriter.mk_node(Kind::BV_AND, {a, _xor[0]});
      }
      else if (a == rewriter.invert_node(_xor[0]))
      {
        return rewriter.mk_node(Kind::BV_AND,
                                {a, rewriter.invert_node(_xor[1])});
      }
      else if (a == rewriter.invert_node(_xor[1]))
      {
        return rewriter.mk_node(Kind::BV_AND,
                                {a, rewriter.invert_node(_xor[0])});
      }
    }
  }
  return node;
}

/* bvashr ------------------------------------------------------------------- */

/**
 * Match special values on either lhs or rhs.
 *
 * match:  (bvashr (_ bv0 N) a)
 * result: (_ bv0 N)
 *
 * match:  (bvashr a (_ bv0 N))
 * result: a
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_ASHR_SPECIAL_CONST>::_apply(Rewriter& rewriter,
                                                            const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (node[0].is_value() && !node[1].is_value())
  {
    const BitVector& value0 = node[0].value<BitVector>();
    if (value0.is_zero())
    {
      return rewriter.nm().mk_value(BitVector::mk_zero(value0.size()));
    }
  }
  else if (!node[0].is_value() && node[1].is_value())
  {
    const BitVector& value1 = node[1].value<BitVector>();
    if (value1.is_zero())
    {
      return node[0];
    }
  }
  return node;
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ASHR_CONST>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  assert(node.num_children() == 2);
  if (node[1].is_value())
  {
    const BitVector& shift = node[1].value<BitVector>();
    uint64_t size          = shift.size();
    BitVector bv_size      = BitVector::from_ui(size, size);

    uint64_t padding = size;
    if (shift.compare(bv_size) < 0)
    {
      assert(!shift.is_zero());
      padding = shift.to_uint64(false);
    }

    Node zero = rewriter.nm().mk_value(BitVector::mk_zero(padding));
    Node ones = rewriter.nm().mk_value(BitVector::mk_ones(padding));

    Node msb =
        rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, size - 1});
    Node cond = rewriter.mk_node(
        Kind::EQUAL, {msb, rewriter.nm().mk_value(BitVector::mk_one(1))});

    Node ite = rewriter.mk_node(Kind::ITE, {cond, ones, zero});

    if (padding == size)
    {
      return ite;
    }
    Node extr =
        rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, padding});
    return rewriter.mk_node(Kind::BV_CONCAT, {ite, extr});
  }
  return node;
}

/* bvconcat ----------------------------------------------------------------- */

/**
 * match:  (bvconcat (bvconcat a (_ bvX n)) (_ bvY m))
 * result: (bvconcat a (_ bvZ n+m)) with bvZ = (bvconcat (_ bvX n) (_ bvY m))
 *
 * match:  (bvconcat (_ bvX m) (bvconcat (_ bvY n) a))
 * result: (bvconcat (_ bvZ n+m) a) with bvZ = (bvconcat (_ bvX n) (_ bvY m))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_CONCAT_CONST>::_apply(Rewriter& rewriter,
                                                      const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].kind() == Kind::BV_CONCAT && node[0][1].is_value()
      && node[1].is_value())
  {
    return rewriter.mk_node(
        Kind::BV_CONCAT,
        {node[0][0], rewriter.mk_node(Kind::BV_CONCAT, {node[0][1], node[1]})});
  }
  else if (node[1].kind() == Kind::BV_CONCAT && node[1][0].is_value()
           && node[0].is_value())
  {
    return rewriter.mk_node(
        Kind::BV_CONCAT,
        {rewriter.mk_node(Kind::BV_CONCAT, {node[0], node[1][0]}), node[1][1]});
  }
  return node;
}

/**
 * match:  (bvconcat
 *            ((_ extract h1 l1) a)
 *            ((_ extract h2 l2) a))
 *         with l1 = h2 + 1
 * result: ((_ extract h1 l2) a)
 *
 * match:  (bvconcat
 *            (bvnot ((_ extract h1 l1) a))
 *            (bvnot ((_ extract h2 l2) a)))
 *         with l1 = h2 + 1
 * result: (bvnot ((_ extract h1 l2) a))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_CONCAT_EXTRACT>::_apply(Rewriter& rewriter,
                                                        const Node& node)
{
  assert(node.num_children() == 2);
  bool inverted     = node[0].is_inverted() && node[1].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];
  const Node& node1 = inverted ? node[1][0] : node[1];
  if (node0.kind() == Kind::BV_EXTRACT && node1.kind() == Kind::BV_EXTRACT
      && node0[0] == node1[0] && node0.index(1) == node1.index(0) + 1)
  {
    Node res = rewriter.mk_node(
        Kind::BV_EXTRACT, {node0[0]}, {node0.index(0), node1.index(1)});
    return inverted ? rewriter.invert_node(res) : res;
  }
  return node;
}

/**
 * match:  (bvconcat (bvand a b) c)
 * result: (bvand (bvconcat a c) (bvconcat b c))
 *
 * match:  (bvconcat (bvnot (bvand a b)) c)
 * result: (bvand (bvconcat a (bvnot c)) (bvconcat b (bvnot c)))
 *
 * match:  (bvconcat a (bvand b c))
 * result: (bvand (bvconcat a b) (bvconcat a c))
 *
 * match:  (bvconcat a (bvnot (bvand b c)))
 * result: (bvand (bvconcat (bvnot a) b) (bvconcat (bvnot a) c))
 *
 * where `a` or `b` are either a constant or value.
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_CONCAT_AND>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  assert(node.num_children() == 2);
  bool inverted0    = node[0].is_inverted();
  const Node& node0 = inverted0 ? node[0][0] : node[0];
  bool inverted1    = node[1].is_inverted();
  const Node& node1 = inverted1 ? node[1][0] : node[1];
  if (node0.kind() == Kind::BV_AND
      && (is_const_val(node0[0]) || is_const_val(node0[1])))
  {
    return rewriter.invert_node_if(
        inverted0,
        rewriter.mk_node(
            Kind::BV_AND,
            {rewriter.mk_node(
                 Kind::BV_CONCAT,
                 {node0[0], rewriter.invert_node_if(inverted0, node[1])}),
             rewriter.mk_node(
                 Kind::BV_CONCAT,
                 {node0[1], rewriter.invert_node_if(inverted0, node[1])})}));
  }
  else if (node1.kind() == Kind::BV_AND
           && (is_const_val(node1[0]) || is_const_val(node1[1])))
  {
    return rewriter.invert_node_if(
        inverted1,
        rewriter.mk_node(
            Kind::BV_AND,
            {rewriter.mk_node(
                 Kind::BV_CONCAT,
                 {rewriter.invert_node_if(inverted1, node[0]), node1[0]}),
             rewriter.mk_node(
                 Kind::BV_CONCAT,
                 {rewriter.invert_node_if(inverted1, node[0]), node1[1]})}));
  }
  return node;
}

/* bvextract ---------------------------------------------------------------- */

/**
 * match:  ((_ extract (N - 1) 0) a)
 * result: a
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_EXTRACT_FULL>::_apply(Rewriter& rewriter,
                                                      const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  assert(node.num_indices() == 2);
  if (node.index(0) == node[0].type().bv_size() - 1 && node.index(1) == 0)
  {
    return node[0];
  }
  return node;
}

/**
 * match:  ((_ extract u2 l2) ((_ extract u1 l1) a))
 * result: ((_ extract (l1 + u2) (l1 + l2)) a)
 *
 * match:  ((_ extract u2 l2) (bvnot ((_ extract u1 l1) a)))
 * result: ((_ extract (l1 + u2) (l1 + l2)) (bvnot a))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_EXTRACT_EXTRACT>::_apply(Rewriter& rewriter,
                                                         const Node& node)
{
  assert(node.num_children() == 1);
  assert(node.num_indices() == 2);
  bool inverted     = node[0].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];
  if (node0.kind() == Kind::BV_EXTRACT)
  {
    return rewriter.mk_node(
        Kind::BV_EXTRACT,
        {rewriter.invert_node_if(inverted, node0[0])},
        {node0.index(1) + node.index(0), node0.index(1) + node.index(1)});
  }
  return node;
}

/**
 * match: ((_ extract (m - 1) 0) (concat a_[n] b_[m]))
 * result: b
 *
 * match: ((_ extract (m - 1) 0) (bvnot (concat a_[n] b_[m])))
 * result: (bvnot b)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_EXTRACT_CONCAT_FULL_RHS>::_apply(
    Rewriter& rewriter, const Node& node)
{
  assert(node.num_children() == 1);
  assert(node.num_indices() == 2);
  bool inverted     = node[0].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];

  if (node0.kind() == Kind::BV_CONCAT)
  {
    uint64_t m = node0[1].type().bv_size();
    if (node.index(0) == m - 1 && node.index(1) == 0)
    {
      return rewriter.invert_node_if(inverted, node0[1]);
    }
  }
  return node;
}

/**
 * match: ((_ extract (n + m - 1) m) (concat a_[n] b_[m]))
 * result: a
 *
 * match: ((_ extract (n + m - 1) m) (bvnot (concat a_[n] b_[m])))
 * result: (bvnot a)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_EXTRACT_CONCAT_FULL_LHS>::_apply(
    Rewriter& rewriter, const Node& node)
{
  assert(node.num_children() == 1);
  assert(node.num_indices() == 2);
  bool inverted     = node[0].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];

  if (node0.kind() == Kind::BV_CONCAT)
  {
    uint64_t n = node0[0].type().bv_size();
    uint64_t m = node0[1].type().bv_size();
    if (node.index(0) == n + m - 1 && node.index(1) == m)
    {
      return rewriter.invert_node_if(inverted, node0[0]);
    }
  }
  return node;
}

/**
 * match:  ((_ extract u l) (concat a_[n] b_[m])) with u < m
 * result: ((_ extract u l) b)
 *
 * match:  ((_ extract u l) (bvnot (concat a_[n] b_[m]))) with u < m
 * result: ((_ extract u l) (bvnot b))
 *
 * match:  ((_ extract u l) (concat a_[n] b_[m])) with  l >= m
 * result: ((_ extract (u - m) (l - m)) a)
 *
 * match:  ((_ extract u l) (bvnot (concat a_[n] b_[m]))) with  l >= m
 * result: ((_ extract (u - m) (l - m)) (bvnot a))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_EXTRACT_CONCAT_LHS_RHS>::_apply(
    Rewriter& rewriter, const Node& node)
{
  assert(node.num_children() == 1);
  assert(node.num_indices() == 2);
  bool inverted     = node[0].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];

  if (node0.kind() == Kind::BV_CONCAT)
  {
    uint64_t m = node0[1].type().bv_size();
    uint64_t u = node.index(0);
    uint64_t l = node.index(1);
    if (u < m)
    {
      return rewriter.mk_node(Kind::BV_EXTRACT,
                              {rewriter.invert_node_if(inverted, node0[1])},
                              {u, l});
    }
    else if (l >= m)
    {
      return rewriter.mk_node(Kind::BV_EXTRACT,
                              {rewriter.invert_node_if(inverted, node0[0])},
                              {u - m, l - m});
    }
  }
  return node;
}

/**
 * match:  ((_ extract u 0) (concat a_[n] b_[m])) with u >= m
 * result: (concat ((_ extract (u - m) 0) a) b)
 *
 * match:  ((_ extract u 0) (bvnot (concat a b))) with u >= m
 * result: (concat ((_ extract (u - m) 0) (bvnot a)) (bvnot b))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_EXTRACT_CONCAT>::_apply(Rewriter& rewriter,
                                                        const Node& node)
{
  assert(node.num_children() == 1);
  assert(node.num_indices() == 2);
  bool inverted     = node[0].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];

  if (node0.kind() == Kind::BV_CONCAT)
  {
    uint64_t m = node0[1].type().bv_size();
    uint64_t u = node.index(0);
    uint64_t l = node.index(1);
    if (l == 0 && u >= m)
    {
      if (inverted)
      {
        return rewriter.mk_node(
            Kind::BV_CONCAT,
            {rewriter.mk_node(Kind::BV_EXTRACT,
                              {rewriter.invert_node(node0[0])},
                              {u - m, 0}),
             rewriter.invert_node(node0[1])});
      }
      return rewriter.mk_node(
          Kind::BV_CONCAT,
          {rewriter.mk_node(Kind::BV_EXTRACT, {node0[0]}, {u - m, 0}),
           node0[1]});
    }
  }
  return node;
}

/**
 * match:  ((_ extract u l) (bvand a b))
 *          where a or b are eithe a VALUE, a CONSTANT or a BV_EXTRACT
 * result: (bvand ((_ extract u l) a) ((_ extract u l) b))
 *
 * match:  ((_ extract u l) (bvnot (bvand a b)))
 *          where a or b are eithe a VALUE, a CONSTANT or a BV_EXTRACT
 * result: (bvnot (bvand ((_ extract u l) a) ((_ extract u l) b)))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_EXTRACT_AND>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  assert(node.num_children() == 1);
  assert(node.num_indices() == 2);
  bool inverted     = node[0].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];

  auto is_extractable_and_child = [](const Node& n) {
    const Node& inner = n.is_inverted() ? n[0] : n;
    return is_const_val_extract(n) || inner.kind() == Kind::BV_CONCAT;
  };
  if (node0.kind() == Kind::BV_AND
      && (is_extractable_and_child(node0[0])
          || is_extractable_and_child(node0[1])))
  {
    uint64_t u = node.index(0);
    uint64_t l = node.index(1);
    Node res   = rewriter.mk_node(
        Kind::BV_AND,
        {rewriter.mk_node(Kind::BV_EXTRACT, {node0[0]}, {u, l}),
           rewriter.mk_node(Kind::BV_EXTRACT, {node0[1]}, {u, l})});
    if (inverted)
    {
      res = rewriter.invert_node(res);
    }
    return res;
  }
  return node;
}

/**
 * match:  ((_ extract u l) (ite c a b))
 *          where a or b are eithe a VALUE, a CONSTANT or a BV_EXTRACT
 * result: (ite c ((_ extract u l) a) ((_ extract u l) b))
 *
 * match:  ((_ extract u l) (bvnot (ite c a b)))
 *          where a or b are eithe a VALUE, a CONSTANT or a BV_EXTRACT
 * result: (bvnot (ite c ((_ extract u l) a) ((_ extract u l) b)))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_EXTRACT_ITE>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  assert(node.num_children() == 1);
  assert(node.num_indices() == 2);
  bool inverted     = node[0].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];

  if (node0.kind() == Kind::ITE
      && (is_const_val_extract(node0[1]) || is_const_val_extract(node0[2])))
  {
    uint64_t u = node.index(0);
    uint64_t l = node.index(1);
    Node res   = rewriter.mk_node(
        Kind::ITE,
        {node0[0],
           rewriter.mk_node(Kind::BV_EXTRACT, {node0[1]}, {u, l}),
           rewriter.mk_node(Kind::BV_EXTRACT, {node0[2]}, {u, l})});
    return rewriter.invert_node_if(inverted, res);
  }
  return node;
}

/**
 * match:  ((_ extract u 0) (bvmul a b))
 *         ((_ extract u 0) (bvadd a b))
 *         with u < N / 2
 * result: (bvmul ((_ extract u 0) a) ((_ extract u 0) b))
 *         (bvadd ((_ extract u 0) a) ((_ extract u 0) b))
 *
 * match:  ((_ extract u 0) (bvnot (bvmul a b)))
 *         ((_ extract u 0) (bvnot (bvadd a b)))
 *         with u < N / 2
 * result: (bvnot (bvmul ((_ extract u 0) a) ((_ extract u 0) b)))
 *         (bvnot (bvadd ((_ extract u 0) a) ((_ extract u 0) b)))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_EXTRACT_ADD_MUL>::_apply(Rewriter& rewriter,
                                                         const Node& node)
{
  assert(node.num_children() == 1);
  assert(node.num_indices() == 2);
  const Node& node0 = node[0].is_inverted() ? node[0][0] : node[0];

  if (node.index(1) == 0
      && (node0.kind() == Kind::BV_MUL || node0.kind() == Kind::BV_ADD))
  {
    // Make sure to include BV_NOT here.
    node::node_ref_vector visit{node[0]};
    std::unordered_map<Node, Node> cache;
    uint64_t u = node.index(0);
    uint64_t l = node.index(1);
    do
    {
      const Node& cur     = visit.back();
      auto [it, inserted] = cache.emplace(cur, Node());
      Kind k              = cur.kind();
      if (inserted)
      {
        if (k == Kind::BV_MUL || k == Kind::BV_ADD || k == Kind::BV_NOT)
        {
          visit.insert(visit.end(), cur.begin(), cur.end());
        }
        continue;
      }
      else if (it->second.is_null())
      {
        if (k == Kind::BV_MUL || k == Kind::BV_ADD || k == Kind::BV_NOT)
        {
          std::vector<Node> children;
          for (const Node& c : cur)
          {
            children.push_back(cache.at(c));
          }
          it->second = rewriter.mk_node(k, children);
        }
        else
        {
          it->second = rewriter.mk_node(Kind::BV_EXTRACT, {cur}, {u, l});
        }
      }
      visit.pop_back();
    } while (!visit.empty());
    return cache.at(node[0]);
  }
  return node;
}

/* bvmul -------------------------------------------------------------------- */

/**
 * match:  (bvmul a 0)
 * result: 0
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_ZERO>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  if (node[0].is_value() && node[0].value<BitVector>().is_zero())
  {
    return node[0];
  }
  if (node[1].is_value() && node[1].value<BitVector>().is_zero())
  {
    return node[1];
  }
  return node;
}

/**
 * match:  (bvmul a 1)
 * result: a
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_ONE>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  (void) rewriter;
  if (node[0].is_value() && node[0].value<BitVector>().is_one())
  {
    return node[1];
  }
  if (node[1].is_value() && node[1].value<BitVector>().is_one())
  {
    return node[0];
  }
  return node;
}

/**
 * match:  (bvmul (bvnot (_ bv0 N) a))
 * result: (bvneg a)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_ONES>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  if (node[0].is_value() && node[0].value<BitVector>().is_ones())
  {
    return rewriter.mk_node(Kind::BV_NEG, {node[1]});
  }
  if (node[1].is_value() && node[1].value<BitVector>().is_ones())
  {
    return rewriter.mk_node(Kind::BV_NEG, {node[0]});
  }
  return node;
}

/**
 * match:  (bvmul a <pow2>)
 * result: (bvshl a clz(<pow2>))
 *
 * match:  (bvmul a <-pow2>)
 * match:  (bvshl (bvneg a) clz(<pow2>))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_POW2>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  if (node[0].is_value() || node[1].is_value())
  {
    size_t idx        = node[0].is_value() ? 0 : 1;
    const auto& value = node[idx].value<BitVector>();

    if (value.is_power_of_two())
    {
      Node shift_by = rewriter.nm().mk_value(
          BitVector::from_ui(value.size(), value.count_trailing_zeros()));
      return rewriter.mk_node(Kind::BV_SHL, {node[1 - idx], shift_by});
    }
    auto neg_pow2 = value.bvneg();
    if (neg_pow2.is_power_of_two())
    {
      Node shift_by = rewriter.nm().mk_value(
          BitVector::from_ui(value.size(), neg_pow2.count_trailing_zeros()));
      return rewriter.mk_node(
          Kind::BV_SHL,
          {rewriter.mk_node(Kind::BV_NEG, {node[1 - idx]}), shift_by});
    }
  }
  return node;
}

/**
 * match:  (bvmul a b) with a and b of bit-width 1
 * result: (bvand a b)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_BV1>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].type().bv_size() != 1) return node;
  return rewriter.mk_node(Kind::BV_AND, {node[0], node[1]});
}

/**
 * match:  (bvmul (_ bvX N) (bvmul (_ bvY N) a))
 * result: (bvmul (_ bvZ N) a) with Z = X * Y
 */
namespace {
Node
_rw_bv_mul_const(Rewriter& rewriter, const Node& node, size_t idx)
{
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].is_value() && node[idx1].kind() == Kind::BV_MUL)
  {
    assert(node[idx1].num_children() == 2);
    if (node[idx1][0].is_value())
    {
      return rewriter.mk_node(
          Kind::BV_MUL,
          {rewriter.mk_node(Kind::BV_MUL, {node[idx0], node[idx1][0]}),
           node[idx1][1]});
    }
    else if (node[idx1][1].is_value())
    {
      return rewriter.mk_node(
          Kind::BV_MUL,
          {rewriter.mk_node(Kind::BV_MUL, {node[idx0], node[idx1][1]}),
           node[idx1][0]});
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_CONST>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  Node res = _rw_bv_mul_const(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_mul_const(rewriter, node, 1);
  }
  return res;
}

/*
 * match:  (bvmul (_ bvX N) (bvadd a (_ bvY N))
 * result: (bvadd (bvmul (_ bvX N) a) (_ bvZ N)) with Z = X * Y
 */
namespace {
Node
_rw_bv_mul_const_add(Rewriter& rewriter, const Node& node, size_t idx)
{
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].is_value() && node[idx1].kind() == Kind::BV_ADD)
  {
    assert(node[idx1].num_children() == 2);
    if (node[idx1][0].is_value() || node[idx1][1].is_value())
    {
      return rewriter.mk_node(
          Kind::BV_ADD,
          {rewriter.mk_node(Kind::BV_MUL, {node[idx0], node[idx1][0]}),
           rewriter.mk_node(Kind::BV_MUL, {node[idx0], node[idx1][1]})});
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_CONST_ADD>::_apply(Rewriter& rewriter,
                                                       const Node& node)
{
  Node res = _rw_bv_mul_const_add(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_mul_const_add(rewriter, node, 1);
  }
  return res;
}

/*
 * match:  (bvmul (_ bvX N) (bvshl (_ bvY N) a)
 * result: (bvshl Z a) with Z = X * Y
 */
namespace {
Node
_rw_bv_mul_const_shl(Rewriter& rewriter, const Node& node, size_t idx)
{
  assert(node.num_children() == 2);
  size_t idx1 = 1 - idx;
  if (node[idx].kind() == Kind::BV_SHL && node[idx][0].is_value()
      && node[idx1].is_value())
  {
    return rewriter.mk_node(
        Kind::BV_SHL,
        {rewriter.mk_node(Kind::BV_MUL, {node[idx][0], node[idx1]}),
         node[idx][1]});
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_CONST_SHL>::_apply(Rewriter& rewriter,
                                                       const Node& node)
{
  Node res = _rw_bv_mul_const_shl(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_mul_const_shl(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvmul a (ite c 0 e)) or (bvmul a (ite c t 0))
 * result: (ite c 0 (bvmul e a)) or (ite c (bvmul t a) 0)
 */
namespace {
Node
_rw_bv_mul_ite(Rewriter& rewriter, const Node& node, size_t idx)
{
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].kind() == Kind::ITE
      && ((node[idx0][1].is_value()
           && node[idx0][1].value<BitVector>().is_zero())
          || (node[idx0][2].is_value()
              && node[idx0][2].value<BitVector>().is_zero())))
  {
    return rewriter.mk_node(
        Kind::ITE,
        {node[idx0][0],
         rewriter.mk_node(Kind::BV_MUL, {node[idx0][1], node[idx1]}),
         rewriter.mk_node(Kind::BV_MUL, {node[idx0][2], node[idx1]})});
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_ITE>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  Node res = _rw_bv_mul_ite(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_mul_ite(rewriter, node, 1);
  }
  return res;
}

/**
 * match:  (bvmul (bvneg a) b)
 * result: (bvneg (bvmul a b))
 *
 * match:  (bvmul (bvneg a) (bvneg b))
 * resutl: (bvmul a b)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_NEG>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  assert(node.num_children() == 2);
  Node neg0, neg1;
  if (rewriter.is_bv_neg(node[0], neg0))
  {
    if (rewriter.is_bv_neg(node[1], neg1))
    {
      return rewriter.mk_node(Kind::BV_MUL, {neg0, neg1});
    }
    return rewriter.mk_node(Kind::BV_NEG,
                            {rewriter.mk_node(Kind::BV_MUL, {neg0, node[1]})});
  }
  else if (rewriter.is_bv_neg(node[1], neg1))
  {
    return rewriter.mk_node(Kind::BV_NEG,
                            {rewriter.mk_node(Kind::BV_MUL, {node[0], neg1})});
  }
  return node;
}

/* bvnot -------------------------------------------------------------------- */

/**
 * match:  (bvnot (bvnot a))
 * result: a
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_NOT_BV_NOT>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  (void) rewriter;
  if (node[0].kind() != Kind::BV_NOT) return node;
  return node[0][0];
}

/**
 * match:  (bvnot (bneg a))
 * result: (bvadd a (bvnot (_ bv0 N)))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_NOT_BV_NEG>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  (void) rewriter;
  Node a;
  if (rewriter.is_bv_neg(node[0], a))
  {
    return rewriter.mk_node(
        Kind::BV_ADD,
        {a, rewriter.nm().mk_value(BitVector::mk_ones(node.type().bv_size()))});
  }
  return node;
}

/**
 * match:  (bvnot (concat a (_ bvX N)))
 * result: (concat (bvnot a) (bvnot (_ bvX N)))
 * match:  (bvnot (concat (_ bvX N) a))
 * result: (concat (bvnot (_ bvX N)) (bvnot a))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_NOT_BV_CONCAT>::_apply(Rewriter& rewriter,
                                                       const Node& node)
{
  if (node[0].kind() == Kind::BV_CONCAT
      && (node[0][0].is_value() || node[0][1].is_value()))
  {
    return rewriter.mk_node(Kind::BV_CONCAT,
                            {rewriter.mk_node(Kind::BV_NOT, {node[0][0]}),
                             rewriter.mk_node(Kind::BV_NOT, {node[0][1]})});
  }
  return node;
}

/* bvshl -------------------------------------------------------------------- */

/**
 * Match special values on either lhs or rhs.
 *
 * match:  (bvshl (_ bv0 N) a)
 * result: (_ bv0 N)
 *
 * match:  (bvshl a (_ bv0 N))
 * result: a
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SHL_SPECIAL_CONST>::_apply(Rewriter& rewriter,
                                                           const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (node[0].is_value() && !node[1].is_value())
  {
    const BitVector& value0 = node[0].value<BitVector>();
    if (value0.is_zero())
    {
      return rewriter.nm().mk_value(BitVector::mk_zero(value0.size()));
    }
  }
  else if (!node[0].is_value() && node[1].is_value())
  {
    const BitVector& value1 = node[1].value<BitVector>();
    if (value1.is_zero())
    {
      return node[0];
    }
  }
  return node;
}

/**
 * match:  (bvshl a (_ bvX N)) with X >= N
 * result: (_ bv0 N)
 *
 * match:  (bvshl a (_ bvX N)) with N <= 64
 * result: (bvconcat ((_ extract (N - X - 1) 0) a) (_ bv0 X))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SHL_CONST>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  assert(node.num_children() == 2);
  if (node[1].is_value())
  {
    const BitVector& shift = node[1].value<BitVector>();
    uint64_t size          = shift.size();
    BitVector bv_size      = BitVector::from_ui(size, size);
    if (shift.compare(bv_size) >= 0)
    {
      return rewriter.nm().mk_value(BitVector::mk_zero(size));
    }
    assert(!shift.is_zero());
    uint64_t uishift = shift.to_uint64(false);
    return rewriter.mk_node(
        Kind::BV_CONCAT,
        {rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - uishift - 1, 0}),
         rewriter.nm().mk_value(BitVector::mk_zero(uishift))});
  }
  return node;
}

/* bvshr -------------------------------------------------------------------- */

/**
 * Match special values on either lhs or rhs.
 *
 * match:  (bvlshr (_ bv0 N) a)
 * result: (_ bv0 N)
 *
 * match:  (bvlshr a (_ bv0 N))
 * result: a
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SHR_SPECIAL_CONST>::_apply(Rewriter& rewriter,
                                                           const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (node[0].is_value() && !node[1].is_value())
  {
    const BitVector& value0 = node[0].value<BitVector>();
    if (value0.is_zero())
    {
      return rewriter.nm().mk_value(BitVector::mk_zero(value0.size()));
    }
  }
  else if (!node[0].is_value() && node[1].is_value())
  {
    const BitVector& value1 = node[1].value<BitVector>();
    if (value1.is_zero())
    {
      return node[0];
    }
  }
  return node;
}

/**
 * match:  (bvshr a (_ bvX N)) with X >= N
 * result: (_ bv0 N)
 *
 * match:  (bvshr a (_ bvX N)) with N <= 64
 * result: (bvconcat (_ bv0 X) ((_ extract (N - 1) X) a))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SHR_CONST>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  assert(node.num_children() == 2);
  if (node[1].is_value())
  {
    const BitVector& shift = node[1].value<BitVector>();
    uint64_t size          = shift.size();
    BitVector bv_size      = BitVector::from_ui(size, size);
    if (shift.compare(bv_size) >= 0)
    {
      return rewriter.nm().mk_value(BitVector::mk_zero(size));
    }
    uint64_t uishift = shift.to_uint64(false);
    return rewriter.mk_node(
        Kind::BV_CONCAT,
        {rewriter.nm().mk_value(BitVector::mk_zero(uishift)),
         rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, uishift})});
  }
  return node;
}

/**
 * match:  (bvshr a a)
 * result: (_ bv0 N)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SHR_SAME>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (node[0] == node[1])
  {
    return rewriter.nm().mk_value(BitVector::mk_zero(node.type().bv_size()));
  }
  return node;
}

/**
 * match:  (bvshr (bvnot a) a)
 * result: (bvshr (bvnot (_ bv0 N)) a)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SHR_NOT>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  assert(node.num_children() == 2);
  if (rewrite::utils::is_inverted_of(node[0], node[1]))
  {
    return rewriter.mk_node(
        Kind::BV_SHR,
        {rewriter.nm().mk_value(BitVector::mk_ones(node.type().bv_size())),
         node[1]});
  }
  return node;
}

/* bvslt -------------------------------------------------------------------- */

/**
 * Match special values on either lhs or rhs.
 *
 * match:  (bvslt (_ bv01..1 N) a)
 * result: false
 *
 * match:  (bvslt (_ bv10..0 N) a)
 * result: (distinct (_ bv10..0 N) a)
 *
 * match:  (bvslt a (_ bv01..1 N))
 * result: (distinct a (_ bv01..1 N))
 *
 * match:  (bvslt a (_ bv10..0 N))
 * result: false
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SLT_SPECIAL_CONST>::_apply(Rewriter& rewriter,
                                                           const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].is_value() && !node[1].is_value())
  {
    const BitVector& value0 = node[0].value<BitVector>();
    if (value0.is_max_signed())
    {
      // max_signed < node[1]  --->  false
      return rewriter.nm().mk_value(false);
    }
    if (value0.is_min_signed())
    {
      // min_signed < node[1]  --->  node[1] != min_signed
      return rewriter.invert_node(
          rewriter.mk_node(Kind::EQUAL, {node[0], node[1]}));
    }
  }
  else if (!node[0].is_value() && node[1].is_value())
  {
    const BitVector& value1 = node[1].value<BitVector>();
    if (value1.is_max_signed())
    {
      // node[0] < max_signed --->  node[0] != node[1]
      return rewriter.invert_node(
          rewriter.mk_node(Kind::EQUAL, {node[0], node[1]}));
    }
    if (value1.is_min_signed())
    {
      // node[0] < min_signed  --->  false
      return rewriter.nm().mk_value(false);
    }
  }
  return node;
}

/**
 * match:  (bvslt a a)
 * result: false
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SLT_SAME>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (node[0] == node[1])
  {
    return rewriter.nm().mk_value(false);
  }
  return node;
}

/**
 * match:  (bvslt a b) with a and b of bit-width 1
 * result: (= (bvand a (bvnot b)) (_ bv1 1))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SLT_BV1>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].type().bv_size() != 1) return node;
  return rewriter.mk_node(
      Kind::EQUAL,
      {rewriter.mk_node(Kind::BV_AND, {node[0], rewriter.invert_node(node[1])}),
       rewriter.nm().mk_value(BitVector::mk_one(1))});
}

/**
 * match:  (bvslt (bvconcat b a) (bvconcat c a))
 * result: (bvslt b c)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SLT_CONCAT>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].kind() == Kind::BV_CONCAT && node[1].kind() == Kind::BV_CONCAT
      && node[0][1] == node[1][1])
  {
    return rewriter.mk_node(Kind::BV_SLT, {node[0][0], node[1][0]});
  }
  return node;
}

/**
 * match:  (bvslt (ite x a b) (ite x c d))
 *         where either a = c or b = d
 * result: (ite x (bvslt a c) (bvslt b d))
 *
 * match:  (bvslt (bvnot (ite x a b)) (bvnot (ite x c d)))
 *         where either a = c or b = d
 * result: (ite x (bvslt (bvnot a) (bvnot c)) (bvslt (bvnot b) (bvnot d)))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_SLT_ITE>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  assert(node.num_children() == 2);
  bool inverted     = node[0].is_inverted() && node[1].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];
  const Node& node1 = inverted ? node[1][0] : node[1];

  if (node0.kind() == Kind::ITE && node1.kind() == Kind::ITE
      && node0[0] == node1[0] && (node0[1] == node1[1] || node0[2] == node1[2]))
  {
    return rewriter.mk_node(
        Kind::ITE,
        {node0[0],
         rewriter.mk_node(Kind::BV_SLT,
                          {rewriter.invert_node_if(inverted, node0[1]),
                           rewriter.invert_node_if(inverted, node1[1])}),
         rewriter.mk_node(Kind::BV_SLT,
                          {rewriter.invert_node_if(inverted, node0[2]),
                           rewriter.invert_node_if(inverted, node1[2])})});
  }
  return node;
}

/**
 * match: (bvslt 0 (bvudiv c t))
 *        where msb(c) = 0
 * result: (and (bvule t c) (bvult 0 t))
 */

template <>
Node
RewriteRule<RewriteRuleKind::BV_SLT_BV_UDIV1>::_apply(Rewriter& rewriter,
                                                      const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].is_value() && node[0].value<BitVector>().is_zero()
      && node[1].kind() == Kind::BV_UDIV && node[1][0].is_value()
      && !node[1][0].value<BitVector>().msb())
  {
    return rewriter.mk_node(
        Kind::AND,
        {rewriter.mk_node(Kind::BV_ULE, {node[1][1], node[1][0]}),
         rewriter.mk_node(Kind::BV_ULT, {node[0], node[1][1]})});
  }
  return node;
}

/* bvudiv ------------------------------------------------------------------- */

/**
 * Match special values on either lhs or rhs.
 *
 * match:  (bvudiv (_ bv0 N) a)
 * result: (ite (= a (_ bv0 N)) (not (_ bv0 N)) (_ bv0 N))
 *
 * match:  (bvudiv a (_ bv0 N))
 * result: (not (_ bv0 N))
 *
 * match:  (bvudiv a (_ bv1 N))
 * result: a
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_UDIV_SPECIAL_CONST>::_apply(Rewriter& rewriter,
                                                            const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].is_value() && !node[1].is_value())
  {
    const BitVector& value0 = node[0].value<BitVector>();
    if (value0.is_zero())
    {
      Node zero = rewriter.nm().mk_value(BitVector::mk_zero(value0.size()));
      Node ones = rewriter.nm().mk_value(BitVector::mk_ones(value0.size()));
      return rewriter.mk_node(
          Kind::ITE,
          {rewriter.mk_node(Kind::EQUAL, {node[1], zero}), ones, zero});
    }
  }
  else if (!node[0].is_value() && node[1].is_value())
  {
    const BitVector& value1 = node[1].value<BitVector>();
    if (value1.is_zero())
    {
      return rewriter.nm().mk_value(BitVector::mk_ones(value1.size()));
    }
    if (value1.is_one())
    {
      return node[0];
    }
    if (value1.is_power_of_two())
    {
      Node shift_by = rewriter.nm().mk_value(
          BitVector::from_ui(value1.size(), value1.count_trailing_zeros()));
      return rewriter.mk_node(Kind::BV_SHR, {node[0], shift_by});
    }
    if (node[0].kind() == Kind::BV_MUL)
    {
      const Node& m0 = node[0][0];
      const Node& m1 = node[0][1];
      if (m0 == node[1] && m1.kind() == Kind::BV_UDIV && m1[1] == node[1])
      {
        return m1;
      }
      if (m1 == node[1] && m0.kind() == Kind::BV_UDIV && m0[1] == node[1])
      {
        return m0;
      }
    }
  }
  return node;
}

/**
 * match:  (bvudiv a b) with a and b of bit-width 1
 * result: (bvnot (bvand (bvnot a) b))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_UDIV_BV1>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].type().bv_size() != 1) return node;
  return rewriter.invert_node(
      rewriter.mk_node(Kind::BV_AND, {rewriter.invert_node(node[0]), node[1]}));
}

/**
 * match:  (bvudiv a b) where b = pow2(n)
 * result: (concat (_ bv0 n) ((_ extract (N - 1) n) a))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_UDIV_POW2>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  assert(node.num_children() == 2);
  if (node[1].is_value())
  {
    const BitVector& val1 = node[1].value<BitVector>();
    if (val1.is_power_of_two())
    {
      uint64_t n    = val1.count_trailing_zeros();
      uint64_t size = val1.size();
      Node ext = rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, n});
      if (n == 0) return ext;
      return rewriter.mk_node(
          Kind::BV_CONCAT,
          {rewriter.nm().mk_value(BitVector::mk_zero(n)), ext});
    }
  }
  return node;
}

/**
 * match:  (bvudiv a a)
 * result: (ite (= a (_ bv0 N)) (bvnot (_ bv0 N)) (_ bv1 N))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_UDIV_SAME>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0] == node[1])
  {
    NodeManager& nm = rewriter.nm();
    uint64_t size   = node.type().bv_size();
    Node one        = nm.mk_value(BitVector::mk_one(size));
    Node ones       = nm.mk_value(BitVector::mk_ones(size));
    Node zero       = nm.mk_value(BitVector::mk_zero(size));
    return rewriter.mk_node(
        Kind::ITE, {rewriter.mk_node(Kind::EQUAL, {node[0], zero}), ones, one});
  }
  return node;
}

/**
 * match:  (bvudiv (ite c a b) (ite c a d))
 * result: (ite c (bvudiv a a) (bvudiv b d))
 *
 * match:  (bvudiv (ite c a b) (ite c c b))
 * result: (ite c (bvudiv b b) (bvudiv a c))
 *
 * match:  (bvudiv (bvnot (ite c a b)) (bvnot (ite c a d)))
 * result: (ite c (bvudiv (bvnot a) (bvnot a)) (bvudiv (bvnot b) (bvnot d)))
 *
 * match:  (bvudiv (bvnot (ite c a b)) (bvnot (ite c c b)))
 * result: (ite c (bvudiv (bvnot b) (bvnot b)) (bvudiv (bvnot a) (bvnot c)))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_UDIV_ITE>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  bool inverted     = node[0].is_inverted() && node[1].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];
  const Node& node1 = inverted ? node[1][0] : node[1];
  if (node0.kind() == Kind::ITE && node1.kind() == Kind::ITE
      && node0[0] == node1[0] && (node0[1] == node1[1] || node0[2] == node1[2]))
  {
    return rewriter.mk_node(
        Kind::ITE,
        {node0[0],
         rewriter.mk_node(Kind::BV_UDIV,
                          {rewriter.invert_node_if(inverted, node0[1]),
                           rewriter.invert_node_if(inverted, node1[1])}),
         rewriter.mk_node(Kind::BV_UDIV,
                          {rewriter.invert_node_if(inverted, node0[2]),
                           rewriter.invert_node_if(inverted, node1[2])})});
  }
  return node;
}

/* bvult -------------------------------------------------------------------- */

/**
 * Match special values on either lhs or rhs.
 *
 * match:  (bvult (_ bv0 N) a)
 * result: (distinct (_ bv0 N) a)
 *
 * match:  (bvult (not (_ bv0 N)) a)
 * result: false
 *
 * match:  (bvult a (_ bv0 N))
 * result: false
 *
 * match:  (bvult a (_ bv1 N))
 * result: (= a (_ bv0 N))
 *
 * match:  (bvult a (not (_ bv0 N)))
 * result: (distinct a (not (_ bv0 N)))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_ULT_SPECIAL_CONST>::_apply(Rewriter& rewriter,
                                                           const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].is_value() && !node[1].is_value())
  {
    const BitVector& value0 = node[0].value<BitVector>();
    if (value0.is_zero())
    {
      return rewriter.invert_node(
          rewriter.mk_node(Kind::EQUAL, {node[0], node[1]}));
    }
    if (value0.is_ones())
    {
      return rewriter.nm().mk_value(false);
    }
  }
  else if (!node[0].is_value() && node[1].is_value())
  {
    const BitVector& value1 = node[1].value<BitVector>();
    if (value1.is_zero())
    {
      return rewriter.nm().mk_value(false);
    }
    if (value1.is_one())
    {
      return rewriter.mk_node(Kind::EQUAL,
                              {node[0],
                               rewriter.nm().mk_value(BitVector::mk_zero(
                                   node[0].type().bv_size()))});
    }
    if (value1.is_ones())
    {
      return rewriter.invert_node(
          rewriter.mk_node(Kind::EQUAL, {node[0], node[1]}));
    }
  }
  return node;
}

/**
 * match:  (bvult a a)
 * result: false
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_ULT_SAME>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (node[0] == node[1])
  {
    return rewriter.nm().mk_value(false);
  }
  return node;
}

/**
 * match:  (bvult a b) with a and b of bit-width 1
 * result: (= (bvand (bvnot a) b) (_ bv1 1))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_ULT_BV1>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].type().bv_size() == 1)
  {
    return rewriter.mk_node(
        Kind::EQUAL,
        {rewriter.mk_node(Kind::BV_AND,
                          {rewriter.invert_node(node[0]), node[1]}),
         rewriter.nm().mk_value(BitVector::mk_one(1))});
  }
  return node;
}

/**
 * match:  (bvult (bvconcat a b) (bvconcat a c))
 *         (bvult (bvconcat b a) (bvconcat c a))
 * result: (bvult b c)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_ULT_CONCAT>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].kind() == Kind::BV_CONCAT && node[1].kind() == Kind::BV_CONCAT)
  {
    if (node[0][0] == node[1][0])
    {
      return rewriter.mk_node(Kind::BV_ULT, {node[0][1], node[1][1]});
    }
    if (node[0][1] == node[1][1])
    {
      return rewriter.mk_node(Kind::BV_ULT, {node[0][0], node[1][0]});
    }
  }
  return node;
}

/**
 * match:  (bvult (ite x a b) (ite x c d))
 *         where either a = c or b = d
 * result: (ite x (bvult a c) (bvult b d))
 *
 * match:  (bvult (bvnot (ite x a b)) (bvnot (ite x c d)))
 *         where either a = c or b = d
 * result: (ite x (bvult (bvnot a) (bvnot c)) (bvult (bvnot b) (bvnot d)))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_ULT_ITE>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  assert(node.num_children() == 2);
  bool inverted     = node[0].is_inverted() && node[1].is_inverted();
  const Node& node0 = inverted ? node[0][0] : node[0];
  const Node& node1 = inverted ? node[1][0] : node[1];

  if (node0.kind() == Kind::ITE && node1.kind() == Kind::ITE
      && node0[0] == node1[0] && (node0[1] == node1[1] || node0[2] == node1[2]))
  {
    return rewriter.mk_node(
        Kind::ITE,
        {node0[0],
         rewriter.mk_node(Kind::BV_ULT,
                          {rewriter.invert_node_if(inverted, node0[1]),
                           rewriter.invert_node_if(inverted, node1[1])}),
         rewriter.mk_node(Kind::BV_ULT,
                          {rewriter.invert_node_if(inverted, node0[2]),
                           rewriter.invert_node_if(inverted, node1[2])})});
  }
  return node;
}

/* bvurem ------------------------------------------------------------------- */

/**
 * Match special values on either lhs or rhs.
 *
 * match:  (bvurem (_ bv0 N) a)
 * result: (_ bv0 N)
 *
 * match:  (bvurem a (_ bv0 N))
 * result: a
 *
 * match:  (bvurem a (_ bv1 N))
 * result: (_ bv0 N)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_UREM_SPECIAL_CONST>::_apply(Rewriter& rewriter,
                                                            const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (node[0].is_value() && !node[1].is_value())
  {
    const BitVector& value0 = node[0].value<BitVector>();
    if (value0.is_zero())
    {
      return rewriter.nm().mk_value(BitVector::mk_zero(value0.size()));
    }
  }
  else if (!node[0].is_value() && node[1].is_value())
  {
    const BitVector& value1 = node[1].value<BitVector>();
    if (value1.is_zero())
    {
      return node[0];
    }
    if (value1.is_one())
    {
      return rewriter.nm().mk_value(BitVector::mk_zero(value1.size()));
    }
    if (value1.is_power_of_two())
    {
      auto ntz = value1.count_trailing_zeros();
      assert(ntz > 0);
      Node extract =
          rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {ntz - 1, 0});
      return rewriter.mk_node(
          Kind::BV_ZERO_EXTEND, {extract}, {value1.size() - ntz});
    }
  }
  return node;
}

/**
 * match:  (bvurem a b) with a and b of bit-width 1
 * result: (bvand a (bvnot (b))
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_UREM_BV1>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  assert(node.num_children() == 2);
  if (node[0].type().bv_size() != 1) return node;
  return rewriter.mk_node(Kind::BV_AND,
                          {node[0], rewriter.invert_node(node[1])});
}

/**
 * match:  (bvurem a a)
 * result: (_ bv0 N)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_UREM_SAME>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (node[0] == node[1])
  {
    return rewriter.nm().mk_value(BitVector::mk_zero(node.type().bv_size()));
  }
  return node;
}

/* bvxor -------------------------------------------------------------------- */

/**
 * match:  (bvxor a a)
 * result: (_ bv0 N)
 */
template <>
Node
RewriteRule<RewriteRuleKind::BV_XOR_SAME>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (node[0] == node[1])
  {
    return rewriter.nm().mk_value(BitVector::mk_zero(node.type().bv_size()));
  }
  return node;
}

/**
 * Match special values on either lhs or rhs.
 *
 * match:  (bvxor (bvnot (_ bv0 N)) a)
 * result: (bvnot a)
 */
namespace {
Node
_rw_bv_xor_special_const(Rewriter& rewriter, const Node& node, size_t idx)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  size_t idx0 = idx;
  size_t idx1 = 1 - idx;
  if (node[idx0].is_value() && !node[idx1].is_value())
  {
    if (node[idx0].value<BitVector>().is_zero())
    {
      return node[idx1];
    }
    if (node[idx0].value<BitVector>().is_ones())
    {
      return rewriter.invert_node(node[idx1]);
    }
  }
  return node;
}
}  // namespace

template <>
Node
RewriteRule<RewriteRuleKind::BV_XOR_SPECIAL_CONST>::_apply(Rewriter& rewriter,
                                                           const Node& node)
{
  Node res = _rw_bv_xor_special_const(rewriter, node, 0);
  if (res == node)
  {
    res = _rw_bv_xor_special_const(rewriter, node, 1);
  }
  return res;
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_XOR_NOT>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  if (node[0].is_inverted() && !node[1].is_inverted())
  {
    return rewriter.mk_node(
        Kind::BV_NOT, {rewriter.mk_node(Kind::BV_XOR, {node[0][0], node[1]})});
  }
  else if (!node[0].is_inverted() && node[1].is_inverted())
  {
    return rewriter.mk_node(
        Kind::BV_NOT, {rewriter.mk_node(Kind::BV_XOR, {node[0], node[1][0]})});
  }
  else if (node[0].is_inverted() && node[1].is_inverted())
  {
    return rewriter.mk_node(Kind::BV_XOR, {node[0][0], node[1][0]});
  }
  return node;
}

/* bvcomp ------------------------------------------------------------------- */

template <>
Node
RewriteRule<RewriteRuleKind::BV_COMP_BV1_CONST>::_apply(Rewriter& rewriter,
                                                        const Node& node)
{
  if (node[0].type().bv_size() == 1)
  {
    if (node[0].is_value())
    {
      if (node[0].value<BitVector>().is_true())
      {
        return node[1];
      }
      else
      {
        return rewriter.invert_node(node[1]);
      }
    }
    else if (node[1].is_value())
    {
      if (node[1].value<BitVector>().is_true())
      {
        return node[0];
      }
      else
      {
        return rewriter.invert_node(node[0]);
      }
    }
  }

  return node;
}

/* ----Evaluation (Constant Folding) Rules ---------------------------------- */

template <>
Node
RewriteRule<RewriteRuleKind::BV_ADD_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvadd(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_AND_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvand(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ASHR_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvashr(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_COMP_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().compare(node[1].value<BitVector>()) == 0
          ? BitVector::mk_true()
          : BitVector::mk_false());
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_CONCAT_EVAL>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvconcat(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_DEC_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(node[0].value<BitVector>().bvdec());
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_EXTRACT_EVAL>::_apply(Rewriter& rewriter,
                                                      const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  assert(node.num_indices() == 2);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvextract(node.index(0), node.index(1)));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_INC_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(node[0].value<BitVector>().bvinc());
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_MUL_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvmul(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SMULO_EVAL>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().is_smul_overflow(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_UMULO_EVAL>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().is_umul_overflow(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_USUBO_EVAL>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().is_usub_overflow(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_NAND_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvnand(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_NEG_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(node[0].value<BitVector>().bvneg());
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_NEGO_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(node[0].value<BitVector>().is_neg_overflow());
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_NOR_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvnor(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_NOT_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(node[0].value<BitVector>().bvnot());
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_OR_EVAL>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvor(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_REDAND_EVAL>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(node[0].value<BitVector>().bvredand());
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_REDOR_EVAL>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(node[0].value<BitVector>().bvredor());
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_REDXOR_EVAL>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(node[0].value<BitVector>().bvredxor());
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_REPEAT_EVAL>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  assert(node.num_indices() == 1);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvrepeat(node.index(0)));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ROL_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvrol(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ROLI_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  assert(node.num_indices() == 1);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvroli(node.index(0)));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ROR_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvror(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_RORI_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  assert(node.num_indices() == 1);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvrori(node.index(0)));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_UADDO_EVAL>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().is_uadd_overflow(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SADDO_EVAL>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().is_sadd_overflow(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SHL_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvshl(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SHR_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvshr(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SLE_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().signed_compare(node[1].value<BitVector>())
      <= 0);
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SLT_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().signed_compare(node[1].value<BitVector>())
      < 0);
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SGE_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().signed_compare(node[1].value<BitVector>())
      >= 0);
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SGT_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().signed_compare(node[1].value<BitVector>())
      > 0);
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_UDIV_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvudiv(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SDIV_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvsdiv(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SDIVO_EVAL>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().is_sdiv_overflow(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SMOD_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvsmod(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SREM_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvsrem(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SUB_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvsub(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SSUBO_EVAL>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().is_ssub_overflow(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ULE_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().compare(node[1].value<BitVector>()) <= 0);
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ULT_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().compare(node[1].value<BitVector>()) < 0);
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_UGE_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().compare(node[1].value<BitVector>()) >= 0);
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_UGT_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().compare(node[1].value<BitVector>()) > 0);
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_UREM_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvurem(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_XOR_EVAL>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvxor(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_XNOR_EVAL>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 2);
  if (!node[0].is_value() || !node[1].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvxnor(node[1].value<BitVector>()));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SIGN_EXTEND_EVAL>::_apply(Rewriter& rewriter,
                                                          const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  assert(node.num_indices() == 1);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvsext(node.index(0)));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ZERO_EXTEND_EVAL>::_apply(Rewriter& rewriter,
                                                          const Node& node)
{
  (void) rewriter;
  assert(node.num_children() == 1);
  assert(node.num_indices() == 1);
  if (!node[0].is_value()) return node;
  return rewriter.nm().mk_value(
      node[0].value<BitVector>().bvzext(node.index(0)));
}

/* --- Elimination Rules ---------------------------------------------------- */

template <>
Node
RewriteRule<RewriteRuleKind::BV_DEC_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.mk_node(
      Kind::BV_SUB,
      {node[0],
       rewriter.nm().mk_value(BitVector::mk_one(node.type().bv_size()))});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_INC_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.mk_node(
      Kind::BV_ADD,
      {node[0],
       rewriter.nm().mk_value(BitVector::mk_one(node.type().bv_size()))});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_NAND_ELIM>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  return rewriter.invert_node(
      rewriter.mk_node(Kind::BV_AND, {node[0], node[1]}));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_NEG_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.mk_node(
      Kind::BV_ADD,
      {rewriter.invert_node(node[0]),
       rewriter.nm().mk_value(BitVector::mk_one(node.type().bv_size()))});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_NEGO_ELIM>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  assert(node.num_children() == 1);
  return rewriter.mk_node(Kind::EQUAL,
                          {node[0],
                           rewriter.nm().mk_value(BitVector::mk_min_signed(
                               node[0].type().bv_size()))});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_NOR_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.invert_node(
      rewriter.mk_node(Kind::BV_OR, {node[0], node[1]}));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_OR_ELIM>::_apply(Rewriter& rewriter,
                                                 const Node& node)
{
  return rewriter.invert_node(rewriter.mk_node(
      Kind::BV_AND,
      {rewriter.invert_node(node[0]), rewriter.invert_node(node[1])}));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_REDAND_ELIM>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  return rewriter.mk_node(
      Kind::BV_COMP,
      {node[0],
       rewriter.nm().mk_value(BitVector::mk_ones(node[0].type().bv_size()))}

  );
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_REDOR_ELIM>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  return rewriter.invert_node(rewriter.mk_node(
      Kind::BV_COMP,
      {node[0],
       rewriter.nm().mk_value(BitVector::mk_zero(node[0].type().bv_size()))}

      ));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_REDXOR_ELIM>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  Node result = rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {0, 0});
  for (size_t i = 1, size = node[0].type().bv_size(); i < size; ++i)
  {
    const Node& extract = rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {i, i});
    result              = rewriter.mk_node(Kind::BV_XOR, {result, extract});
  }
  return result;
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_REPEAT_ELIM>::_apply(Rewriter& rewriter,
                                                     const Node& node)
{
  Node result = node[0];
  for (size_t i = 1, repeat = node.index(0); i < repeat; ++i)
  {
    result = rewriter.mk_node(Kind::BV_CONCAT, {result, node[0]});
  }
  return result;
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ROL_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  size_t size = node.type().bv_size();

  if (size == 1)
  {
    return node[0];
  }

  NodeManager& nm       = rewriter.nm();
  Node num_bits         = nm.mk_value(BitVector::from_ui(size, size));
  const Node& bits_left = rewriter.mk_node(Kind::BV_UREM, {node[1], num_bits});
  const Node& bits_right =
      rewriter.mk_node(Kind::BV_SUB, {num_bits, bits_left});
  return rewriter.mk_node(
      Kind::BV_OR,
      {rewriter.mk_node(Kind::BV_SHL, {node[0], bits_left}),
       rewriter.mk_node(Kind::BV_SHR, {node[0], bits_right})});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ROLI_ELIM>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  uint64_t size      = node.type().bv_size();
  uint64_t rotate_by = node.index(0) % size;
  if (rotate_by)
  {
    return rewriter.mk_node(
        Kind::BV_CONCAT,
        {rewriter.mk_node(
             Kind::BV_EXTRACT, {node[0]}, {size - rotate_by - 1, 0}),
         rewriter.mk_node(
             Kind::BV_EXTRACT, {node[0]}, {size - 1, size - rotate_by})});
  }
  return node[0];
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ROR_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  size_t size = node.type().bv_size();

  if (size == 1)
  {
    return node[0];
  }

  NodeManager& nm        = rewriter.nm();
  Node num_bits          = nm.mk_value(BitVector::from_ui(size, size));
  const Node& bits_right = rewriter.mk_node(Kind::BV_UREM, {node[1], num_bits});
  const Node& bits_left =
      rewriter.mk_node(Kind::BV_SUB, {num_bits, bits_right});
  return rewriter.mk_node(
      Kind::BV_OR,
      {rewriter.mk_node(Kind::BV_SHL, {node[0], bits_left}),
       rewriter.mk_node(Kind::BV_SHR, {node[0], bits_right})});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_RORI_ELIM>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  uint64_t size      = node.type().bv_size();
  uint64_t rotate_by = node.index(0) % size;
  if (rotate_by)
  {
    return rewriter.mk_node(
        Kind::BV_CONCAT,
        {rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {rotate_by - 1, 0}),
         rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, rotate_by})});
  }
  return node[0];
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SADDO_ELIM>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  assert(node.num_children() == 2);
  uint64_t size = node[0].type().bv_size();
  const Node& sign0 =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, size - 1});
  const Node& sign1 =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[1]}, {size - 1, size - 1});
  const Node& add = rewriter.mk_node(Kind::BV_ADD, {node[0], node[1]});
  const Node& sign_add =
      rewriter.mk_node(Kind::BV_EXTRACT, {add}, {size - 1, size - 1});

  // Overflow occurs if
  //  1) negative + negative = positive
  //  2) positive + positive = negative
  NodeManager& nm = rewriter.nm();
  Node one        = nm.mk_value(BitVector::mk_one(1));
  Node zero       = nm.mk_value(BitVector::mk_zero(1));
  const Node& both_neg =
      rewriter.mk_node(Kind::AND,
                       {rewriter.mk_node(Kind::EQUAL, {sign0, one}),
                        rewriter.mk_node(Kind::EQUAL, {sign1, one})});
  const Node& both_pos =
      rewriter.mk_node(Kind::AND,
                       {rewriter.mk_node(Kind::EQUAL, {sign0, zero}),
                        rewriter.mk_node(Kind::EQUAL, {sign1, zero})});
  const Node& result_neg = rewriter.mk_node(Kind::EQUAL, {sign_add, one});
  const Node& result_pos = rewriter.mk_node(Kind::EQUAL, {sign_add, zero});

  return rewriter.mk_node(
      Kind::OR,
      {rewriter.mk_node(Kind::AND, {both_neg, result_pos}),
       rewriter.mk_node(Kind::AND, {both_pos, result_neg})});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SDIV_ELIM>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  uint64_t size = node.type().bv_size();

  if (size == 1)
  {
    return rewriter.invert_node(rewriter.mk_node(
        Kind::BV_AND, {rewriter.invert_node(node[0]), node[1]}));
  }

  // Exact fold: bvsdiv(bvmul(bvsdiv(x, c), c), c) == bvsdiv(x, c) for all literal c != 0
  if (node[1].is_value())
  {
    const BitVector& val1 = node[1].value<BitVector>();
    // Canonicalize bvsdiv(x, -c) == bvneg(bvsdiv(x, c)) for -c < 0, -c != INT_MIN.
    if (val1.msb() && !val1.is_min_signed())
    {
      Node pos_c = rewriter.nm().mk_value(val1.bvneg());
      return rewriter.mk_node(
          Kind::BV_NEG,
          {rewriter.mk_node(Kind::BV_SDIV, {node[0], pos_c})});
    }
    // Exact fold for positive non-power-of-two constants c:
    //   bvsdiv(bvmul(bvsdiv(x, c), c), c) == bvsdiv(x, c)
    //   bvsdiv(bvneg(bvmul(bvsdiv(x, c), c)), c) == bvneg(bvsdiv(x, c))
    // Because c > 0 is not a power of two, c cannot divide 2^(w-1), so
    // |bvsdiv(x, c) * c| <= 2^(w-1) - 1 and neither multiplication nor bvneg
    // can overflow two's complement.
    if (!val1.msb() && !val1.is_zero() && !val1.is_power_of_two())
    {
      Node arg0 = node[0];
      bool neg_outer = false;
      Node inner_neg;
      if (rewriter.is_bv_neg(arg0, inner_neg) && inner_neg.kind() == Kind::BV_MUL)
      {
        arg0 = inner_neg;
        neg_outer = true;
      }
      // Handle (-c) + (-c) * ~base == (-c) * (-base) == c * base
      if (arg0.kind() == Kind::BV_ADD)
      {
        Node neg_c = rewriter.nm().mk_value(val1.bvneg());
        const Node* mul_part = nullptr;
        if (arg0[0] == neg_c && arg0[1].kind() == Kind::BV_MUL) mul_part = &arg0[1];
        else if (arg0[1] == neg_c && arg0[0].kind() == Kind::BV_MUL) mul_part = &arg0[0];
        if (mul_part != nullptr)
        {
          const Node* not_base = nullptr;
          if ((*mul_part)[0] == neg_c && (*mul_part)[1].is_inverted()) not_base = &(*mul_part)[1];
          else if ((*mul_part)[1] == neg_c && (*mul_part)[0].is_inverted()) not_base = &(*mul_part)[0];
          if (not_base != nullptr)
          {
            const Node& base = (*not_base)[0];
            if (base.kind() == Kind::ITE)
            {
              const Node& u = base[2];
              if (u.kind() == Kind::BV_UDIV && u[1] == node[1]
                  && u[0].kind() == Kind::ITE)
              {
                const Node& x = u[0][2];
                if (rewriter.mk_node(Kind::BV_SDIV, {x, node[1]}) == base)
                {
                  return neg_outer ? rewriter.mk_node(Kind::BV_NEG, {base}) : base;
                }
              }
            }
          }
        }
      }
      if (arg0.kind() == Kind::BV_MUL)
      {
        const Node* cand = nullptr;
        if (arg0[0] == node[1]) cand = &arg0[1];
        else if (arg0[1] == node[1]) cand = &arg0[0];
        if (cand != nullptr)
        {
          Node base = *cand;
          bool neg_cand = false;
          if (rewriter.is_bv_neg(base, inner_neg))
          {
            base = inner_neg;
            neg_cand = true;
          }
          if (base.kind() == Kind::ITE)
          {
            const Node& u = base[2];
            if (u.kind() == Kind::BV_UDIV && u[1] == node[1]
                && u[0].kind() == Kind::ITE)
            {
              const Node& x = u[0][2];
              if (rewriter.mk_node(Kind::BV_SDIV, {x, node[1]}) == base)
              {
                return (neg_outer != neg_cand)
                           ? rewriter.mk_node(Kind::BV_NEG, {base})
                           : base;
              }
            }
          }
        }
      }
    }
  }

  // Extract MSB of operands
  const Node& sign0 =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, size - 1});
  const Node& sign1 =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[1]}, {size - 1, size - 1});

  // Checks whether result must be signed
  const Node& negate_res = rewriter.mk_node(Kind::BV_XOR, {sign0, sign1});

  // Normalize operands to unsigned
  Node one = rewriter.nm().mk_value(BitVector::mk_one(1));
  const Node& abs0 =
      rewriter.mk_node(Kind::ITE,
                       {rewriter.mk_node(Kind::EQUAL, {sign0, one}),
                        rewriter.mk_node(Kind::BV_NEG, {node[0]}),
                        node[0]});
  const Node& abs1 =
      rewriter.mk_node(Kind::ITE,
                       {rewriter.mk_node(Kind::EQUAL, {sign1, one}),
                        rewriter.mk_node(Kind::BV_NEG, {node[1]}),
                        node[1]});

  // Unsigned division
  const Node& udiv = rewriter.mk_node(Kind::BV_UDIV, {abs0, abs1});

  // Negate result if necessary
  return rewriter.mk_node(Kind::ITE,
                          {rewriter.mk_node(Kind::EQUAL, {negate_res, one}),
                           rewriter.mk_node(Kind::BV_NEG, {udiv}),
                           udiv});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SDIVO_ELIM>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  assert(node.num_children() == 2);
  // Overflow if node[0] = min_signed and node[1] = -1
  uint64_t size   = node[0].type().bv_size();
  NodeManager& nm = rewriter.nm();
  Node min_signed = nm.mk_value(BitVector::mk_min_signed(size));
  Node ones       = nm.mk_value(BitVector::mk_ones(size));
  return rewriter.mk_node(Kind::AND,
                          {rewriter.mk_node(Kind::EQUAL, {node[0], min_signed}),
                           rewriter.mk_node(Kind::EQUAL, {node[1], ones})});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SGE_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.invert_node(
      rewriter.mk_node(Kind::BV_SLT, {node[0], node[1]}));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SGT_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.mk_node(Kind::BV_SLT, {node[1], node[0]});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SIGN_EXTEND_ELIM>::_apply(Rewriter& rewriter,
                                                          const Node& node)
{
  uint64_t extend_by = node.index(0);
  if (extend_by)
  {
    NodeManager& nm = rewriter.nm();
    Node zero       = nm.mk_value(BitVector::mk_zero(extend_by));
    Node ones       = nm.mk_value(BitVector::mk_ones(extend_by));
    uint64_t size   = node[0].type().bv_size();
    const Node& sign_bit =
        rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, size - 1});
    return rewriter.mk_node(
        Kind::BV_CONCAT,
        {rewriter.mk_node(
             Kind::ITE,
             {rewriter.mk_node(Kind::EQUAL,
                               {sign_bit, nm.mk_value(BitVector::mk_one(1))}),
              ones,
              zero}),
         node[0]});
  }
  return node[0];
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SLE_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.invert_node(
      rewriter.mk_node(Kind::BV_SLT, {node[1], node[0]}));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SMOD_ELIM>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  uint64_t size   = node.type().bv_size();
  NodeManager& nm = rewriter.nm();
  Node one        = nm.mk_value(BitVector::mk_one(1));
  const Node& sign0 =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, size - 1});
  const Node& sign1 =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[1]}, {size - 1, size - 1});
  // Normalize operands to unsigned
  const Node& abs0 =
      rewriter.mk_node(Kind::ITE,
                       {rewriter.mk_node(Kind::EQUAL, {sign0, one}),
                        rewriter.mk_node(Kind::BV_NEG, {node[0]}),
                        node[0]});
  const Node& abs1 =
      rewriter.mk_node(Kind::ITE,
                       {rewriter.mk_node(Kind::EQUAL, {sign1, one}),
                        rewriter.mk_node(Kind::BV_NEG, {node[1]}),
                        node[1]});
  // Unsigned division
  const Node& urem         = rewriter.mk_node(Kind::BV_UREM, {abs0, abs1});
  const Node& urem_is_zero = rewriter.mk_node(
      Kind::EQUAL, {urem, nm.mk_value(BitVector::mk_zero(size))});
  const Node& neg_urem = rewriter.mk_node(Kind::BV_NEG, {urem});

  // Compute result based on MSB of operands
  Node zero1 = nm.mk_value(BitVector::mk_zero(1));
  const Node& both_pos =
      rewriter.mk_node(Kind::AND,
                       {rewriter.mk_node(Kind::EQUAL, {sign0, zero1}),
                        rewriter.mk_node(Kind::EQUAL, {sign1, zero1})});
  const Node& neg_pos =
      rewriter.mk_node(Kind::AND,
                       {rewriter.mk_node(Kind::EQUAL, {sign0, one}),
                        rewriter.mk_node(Kind::EQUAL, {sign1, zero1})});
  const Node& pos_neg =
      rewriter.mk_node(Kind::AND,
                       {rewriter.mk_node(Kind::EQUAL, {sign0, zero1}),
                        rewriter.mk_node(Kind::EQUAL, {sign1, one})});

  return rewriter.mk_node(
      Kind::ITE,
      {rewriter.mk_node(Kind::OR, {urem_is_zero, both_pos}),
       urem,
       rewriter.mk_node(
           Kind::ITE,
           {neg_pos,
            rewriter.mk_node(Kind::BV_ADD, {neg_urem, node[1]}),
            rewriter.mk_node(Kind::ITE,
                             {pos_neg,
                              rewriter.mk_node(Kind::BV_ADD, {urem, node[1]}),
                              neg_urem})})});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SMULO_ELIM>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  assert(node.num_children() == 2);

  /* Signed multiplication overflow detection.
   * See M.Gok, M.J. Schulte, P.I. Balzola, "Efficient integer multiplication
   * overflow detection circuits", 2001.
   * http://ieeexplore.ieee.org/document/987767 */

  uint64_t size = node[0].type().bv_size();
  Node one      = rewriter.nm().mk_value(BitVector::mk_one(1));

  if (size == 1)
  {
    return rewriter.mk_node(
        Kind::EQUAL, {rewriter.mk_node(Kind::BV_AND, {node[0], node[1]}), one});
  }

  Node mul = rewriter.mk_node(
      Kind::BV_MUL,
      {rewriter.mk_node(Kind::BV_SIGN_EXTEND, {node[0]}, {1}),
       rewriter.mk_node(Kind::BV_SIGN_EXTEND, {node[1]}, {1})});
  if (size == 2)
  {
    return rewriter.mk_node(
        Kind::EQUAL,
        {rewriter.mk_node(
             Kind::BV_XOR,
             {rewriter.mk_node(Kind::BV_EXTRACT, {mul}, {size, size}),
              rewriter.mk_node(Kind::BV_EXTRACT, {mul}, {size - 1, size - 1})}),
         one});
  }

  Node xor0 = rewriter.mk_node(
      Kind::BV_XOR,
      {node[0],
       rewriter.mk_node(Kind::BV_SIGN_EXTEND,
                        {rewriter.mk_node(
                            Kind::BV_EXTRACT, {node[0]}, {size - 1, size - 1})},
                        {size - 1})});
  Node xor1 = rewriter.mk_node(
      Kind::BV_XOR,
      {node[1],
       rewriter.mk_node(Kind::BV_SIGN_EXTEND,
                        {rewriter.mk_node(
                            Kind::BV_EXTRACT, {node[1]}, {size - 1, size - 1})},
                        {size - 1})});

  Node ppc = rewriter.mk_node(Kind::BV_EXTRACT, {xor0}, {size - 2, size - 2});
  Node res = rewriter.mk_node(
      Kind::BV_AND, {rewriter.mk_node(Kind::BV_EXTRACT, {xor1}, {1, 1}), ppc});
  for (uint64_t i = 1; i < size - 2; ++i)
  {
    ppc = rewriter.mk_node(
        Kind::BV_OR,
        {ppc,
         rewriter.mk_node(
             Kind::BV_EXTRACT, {xor0}, {size - 2 - i, size - 2 - i})});
    res = rewriter.mk_node(
        Kind::BV_OR,
        {res,
         rewriter.mk_node(
             Kind::BV_AND,
             {rewriter.mk_node(Kind::BV_EXTRACT, {xor1}, {i + 1, i + 1}),
              ppc})});
  }

  return rewriter.mk_node(
      Kind::EQUAL,
      {rewriter.mk_node(
           Kind::BV_OR,
           {res,
            rewriter.mk_node(
                Kind::BV_XOR,
                {rewriter.mk_node(Kind::BV_EXTRACT, {mul}, {size, size}),
                 rewriter.mk_node(Kind::BV_EXTRACT, {mul}, {size - 1, size - 1})

                })}),
       one});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SREM_ELIM>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  uint64_t size = node.type().bv_size();

  if (size == 1)
  {
    return rewriter.mk_node(Kind::BV_AND,
                            {node[0], rewriter.invert_node(node[1])});
  }

  if (node[1].is_value())
  {
    const BitVector& val1 = node[1].value<BitVector>();
    if (val1.msb() && !val1.is_min_signed())
    {
      return rewriter.mk_node(
          Kind::BV_SREM,
          {node[0], rewriter.nm().mk_value(val1.bvneg())});
    }
    if (val1.is_power_of_two() && !val1.is_one() && !val1.is_min_signed())
    {
      const Node& q = rewriter.mk_node(Kind::BV_SDIV, {node[0], node[1]});
      return rewriter.mk_node(
          Kind::BV_SUB,
          {node[0], rewriter.mk_node(Kind::BV_MUL, {q, node[1]})});
    }
  }

  NodeManager& nm = rewriter.nm();

  const Node& sign0 =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, size - 1});
  const Node& sign1 =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[1]}, {size - 1, size - 1});

  // Normalize operands to unsigned
  Node one = nm.mk_value(BitVector::mk_one(1));
  const Node& abs0 =
      rewriter.mk_node(Kind::ITE,
                       {rewriter.mk_node(Kind::EQUAL, {sign0, one}),
                        rewriter.mk_node(Kind::BV_NEG, {node[0]}),
                        node[0]});
  const Node& abs1 =
      rewriter.mk_node(Kind::ITE,
                       {rewriter.mk_node(Kind::EQUAL, {sign1, one}),
                        rewriter.mk_node(Kind::BV_NEG, {node[1]}),
                        node[1]});

  const Node& urem     = rewriter.mk_node(Kind::BV_UREM, {abs0, abs1});
  const Node& neg_urem = rewriter.mk_node(Kind::BV_NEG, {urem});
  return rewriter.mk_node(
      Kind::ITE, {rewriter.mk_node(Kind::EQUAL, {sign0, one}), neg_urem, urem});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SSUBO_ELIM>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  assert(node.num_children() == 2);
  uint64_t size = node[0].type().bv_size();
  const Node& sign0 =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, size - 1});
  const Node& sign1 =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[1]}, {size - 1, size - 1});
  const Node& sub = rewriter.mk_node(Kind::BV_SUB, {node[0], node[1]});
  const Node& sign_sub =
      rewriter.mk_node(Kind::BV_EXTRACT, {sub}, {size - 1, size - 1});

  // Overflow occurs if
  //  1) negative - positive = positive
  //  2) positive - negative = negative
  Node one  = rewriter.nm().mk_value(BitVector::mk_one(1));
  Node zero = rewriter.nm().mk_value(BitVector::mk_zero(1));
  const Node& neg_pos =
      rewriter.mk_node(Kind::AND,
                       {rewriter.mk_node(Kind::EQUAL, {sign0, one}),
                        rewriter.mk_node(Kind::EQUAL, {sign1, zero})});
  const Node& pos_neg =
      rewriter.mk_node(Kind::AND,
                       {rewriter.mk_node(Kind::EQUAL, {sign0, zero}),
                        rewriter.mk_node(Kind::EQUAL, {sign1, one})});
  const Node& result_neg = rewriter.mk_node(Kind::EQUAL, {sign_sub, one});
  const Node& result_pos = rewriter.mk_node(Kind::EQUAL, {sign_sub, zero});

  return rewriter.mk_node(Kind::OR,
                          {rewriter.mk_node(Kind::AND, {neg_pos, result_pos}),
                           rewriter.mk_node(Kind::AND, {pos_neg, result_neg})});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_SUB_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.mk_node(Kind::BV_ADD,
                          {node[0], rewriter.mk_node(Kind::BV_NEG, {node[1]})});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_UADDO_ELIM>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  const Node& add = rewriter.mk_node(
      Kind::BV_ADD,
      {rewriter.mk_node(Kind::BV_ZERO_EXTEND, {node[0]}, {1}),
       rewriter.mk_node(Kind::BV_ZERO_EXTEND, {node[1]}, {1})});
  uint64_t size = add.type().bv_size();
  Node one      = rewriter.nm().mk_value(BitVector::mk_one(1));
  return rewriter.mk_node(
      Kind::EQUAL,
      {rewriter.mk_node(Kind::BV_EXTRACT, {add}, {size - 1, size - 1}), one});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_UGE_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.invert_node(
      rewriter.mk_node(Kind::BV_ULT, {node[0], node[1]}));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_UGT_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.mk_node(Kind::BV_ULT, {node[1], node[0]});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ULE_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.invert_node(
      rewriter.mk_node(Kind::BV_ULT, {node[1], node[0]}));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_UMULO_ELIM>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  /* Unsigned multiplication overflow detection.
   * See M.Gok, M.J. Schulte, P.I. Balzola, "Efficient integer multiplication
   * overflow detection circuits", 2001.
   * http://ieeexplore.ieee.org/document/987767 */

  uint64_t size = node[0].type().bv_size();

  if (size == 1)
  {
    return rewriter.nm().mk_value(false);
  }

  Node res;
  Node uppc =
      rewriter.mk_node(Kind::BV_EXTRACT, {node[0]}, {size - 1, size - 1});

  for (uint64_t i = 1; i < size; ++i)
  {
    Node aand = rewriter.mk_node(
        Kind::BV_AND,
        {rewriter.mk_node(Kind::BV_EXTRACT, {node[1]}, {i, i}), uppc});
    if (res.is_null())
    {
      res = aand;
    }
    else
    {
      res = rewriter.mk_node(Kind::BV_OR, {res, aand});
    }
    uppc = rewriter.mk_node(
        Kind::BV_OR,
        {rewriter.mk_node(
             Kind::BV_EXTRACT, {node[0]}, {size - 1 - i, size - 1 - i}),
         uppc});
  }
  Node mul = rewriter.mk_node(
      Kind::BV_MUL,
      {rewriter.mk_node(Kind::BV_ZERO_EXTEND, {node[0]}, {1}),
       rewriter.mk_node(Kind::BV_ZERO_EXTEND, {node[1]}, {1})});
  res = rewriter.mk_node(
      Kind::BV_OR,
      {res, rewriter.mk_node(Kind::BV_EXTRACT, {mul}, {size, size})});
  return rewriter.mk_node(Kind::EQUAL,
                          {res, rewriter.nm().mk_value(BitVector::mk_one(1))});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_USUBO_ELIM>::_apply(Rewriter& rewriter,
                                                    const Node& node)
{
  return rewriter.mk_node(Kind::BV_ULT, {node[0], node[1]});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_XNOR_ELIM>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  return rewriter.invert_node(
      rewriter.mk_node(Kind::BV_XOR, {node[0], node[1]}));
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_XOR_ELIM>::_apply(Rewriter& rewriter,
                                                  const Node& node)
{
  return rewriter.mk_node(Kind::BV_AND,
                          {rewriter.mk_node(Kind::BV_OR, {node[0], node[1]}),
                           rewriter.invert_node(rewriter.mk_node(
                               Kind::BV_AND, {node[0], node[1]}))});
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_ZERO_EXTEND_ELIM>::_apply(Rewriter& rewriter,
                                                          const Node& node)
{
  uint64_t extend_by = node.index(0);
  if (extend_by)
  {
    Node zero = rewriter.nm().mk_value(BitVector::mk_zero(extend_by));
    return rewriter.mk_node(Kind::BV_CONCAT, {zero, node[0]});
  }
  return node[0];
}

template <>
Node
RewriteRule<RewriteRuleKind::BV_COMP_ELIM>::_apply(Rewriter& rewriter,
                                                   const Node& node)
{
  NodeManager& nm = rewriter.nm();
  return rewriter.mk_node(Kind::ITE,
                          {rewriter.mk_node(Kind::EQUAL, {node[0], node[1]}),
                           nm.mk_value(BitVector::mk_one(1)),
                           nm.mk_value(BitVector::mk_zero(1))});
}

/* -------------------------------------------------------------------------- */

}  // namespace bzla
