/***
 * Bitwuzla: Satisfiability Modulo Theories (SMT) solver.
 *
 * Copyright (C) 2022 by the authors listed in the AUTHORS file at
 * https://github.com/bitwuzla/bitwuzla/blob/main/AUTHORS
 *
 * This file is part of Bitwuzla under the MIT license. See COPYING for more
 * information at https://github.com/bitwuzla/bitwuzla/blob/main/COPYING
 */

#ifndef BZLA_PREPROCESS_PASS_VARIABLE_SUBSTITUTION_H_INCLUDED
#define BZLA_PREPROCESS_PASS_VARIABLE_SUBSTITUTION_H_INCLUDED

#include <functional>
#include <tuple>

#include "backtrack/unordered_map.h"
#include "preprocess/preprocessing_pass.h"
#include "util/statistics.h"

namespace bzla::preprocess::pass {

/**
 * Preprocessing pass to perform term substitution based on top-level
 * equalities.
 */
class PassVariableSubstitution : public PreprocessingPass
{
 public:
  PassVariableSubstitution(Env& env,
                           backtrack::BacktrackManager* backtrack_mgr);

  void apply(AssertionVector& assertions) override;

  /** Exclude variables from being substituted. */
  void exclude(const std::unordered_set<Node>& exclude);

  /** Process term and apply currently cached substitutions. */
  Node process(const Node& term) override;

  /** Get current set of substitutions. */
  const std::unordered_map<Node, Node>& substitutions() const;

  /** Get substitution assertion for substituted variable. */
  const Node& substitution_assertion(const Node& var) const;

 private:
  /**
   * Extract variable substitution, if possible.
   * @param assertion The assertion to extract a variable substitution from.
   * @return A pair that maps variable to substitution, if successful, and
   *         a pair of null nodes, otherwise.
   */
  std::pair<Node, Node> find_substitution(const Node& assertion);
  std::vector<Node> normalize_for_substitution(const Node& assertion);
  std::pair<Node, Node> normalize_substitution_eq(const Node& node);
  std::pair<Node, Node> normalize_substitution_bv_ineq(const Node& node);
  std::vector<Node> normalize_substitution_eq_bv_concat(const Node& node);

  /**
   * Register `var = term` derived from the assertion at index `index` as
   * substitution candidate. Swaps `var` and `term` if `term` is a variable
   * that is the better candidate.
   * @return False if neither side can be substituted.
   */
  bool add_candidate(const AssertionVector& assertions,
                     Node var,
                     Node term,
                     const Node& assertion,
                     size_t index);

  /** @return Whether `var` can be substituted at all. */
  bool can_substitute(const Node& var) const;

  /**
   * @return Whether `term` is a concatenation of variables that can be
   *         substituted and do not have a substitution candidate yet.
   */
  bool is_concat_of_vars(const Node& term) const;

  /**
   * Substitute the current substitutions and candidates in `term`.
   *
   * Rebuilt nodes are rewritten on construction, unchanged nodes are kept as
   * is, i.e., the result is rewritten if `term` is.
   *
   * Cyclic candidates are detected lazily: a node reached again while it is
   * still being expanded closes a cycle, which is broken by moving the
   * innermost candidate on the current path to its next substitution term.
   */
  Node substitute(const Node& term);

  /**
   * Substitute the current substitutions in `term`, except for `var`. Used
   * for substitution constraints that must be kept. Requires rewritten
   * `term`, as substitute().
   */
  Node substitute_except(const Node& term, const Node& var);

  /** Clear the substitution cache if substitutions were popped. */
  void sync_cache();

  /** Start a new substitution epoch for the current candidates. */
  void new_epoch();

  /**
   * @return The id below which nodes of the substitution term of `var`
   *         cannot contain variables that still need to be substituted.
   */
  uint64_t subst_id_threshold(const Node& var) const;

  /**
   * Determines whether `var` occurs in the assertions of previous
   * preprocessing calls. These assertions are not reprocessed, so the
   * substitution constraint of such a variable must be kept.
   */
  bool occurs_in_previous(const AssertionVector& assertions, const Node& var);

  void process_extracts(
      const std::unordered_map<Node, std::vector<std::pair<Node, Node>>>&
          extract_map,
      AssertionVector& assertions);

  void process_selects(
      const std::unordered_map<Node, std::vector<std::pair<Node, Node>>>&
          select_map,
      AssertionVector& assertions);

  /** Helper struct for extract elimination. */
  struct Range
  {
    uint64_t upper;
    uint64_t lower;
    std::vector<Node> terms;
  };

  /**
   * Compute the non-overlapping set of given index ranges indices.
   */
  std::vector<Range> compute_non_overlapping(
      NodeManager& nm,
      uint64_t size,
      std::unordered_map<std::pair<uint64_t, uint64_t>, std::vector<Node>>&
          indices);

  /** Substitution candidates of a variable found in the current apply(). */
  struct Candidate
  {
    /** Candidate terms with their substitution assertions and indices. */
    std::vector<std::tuple<Node, Node, size_t>> terms;
    /** Index of the selected term, terms.size() if all terms are cyclic. */
    size_t selected = 0;
    /** True if the substitution constraint must be kept. */
    bool keep = false;
  };

  /** Current set of variable substitutions. */
  backtrack::unordered_map<Node, Node> d_substitutions;
  /** Maps substituted variable to its substitution assertion. */
  backtrack::unordered_map<Node, Node> d_substitution_assertions;
  /**
   * Maps assertion stack index to substituted variable for substitution
   * assertions that must be kept.
   */
  backtrack::unordered_map<size_t, Node> d_keep;

  /** Substitution candidates of the current apply(). */
  std::unordered_map<Node, Candidate> d_candidates;
  /** Candidate variables in the order they were found. */
  std::vector<Node> d_candidate_vars;
  /**
   * Maps substitution assertions of the current apply() derived from extracts
   * to the number of extracts they eliminate, counted if the candidate is
   * selected.
   */
  std::unordered_map<Node, size_t> d_extract_eqs;
  /**
   * Maps substitution assertions of the current apply() derived from selects
   * to the number of selects they eliminate, counted if the candidate is
   * selected.
   */
  std::unordered_map<Node, size_t> d_select_eqs;

  /**
   * Substitution cache, maps nodes to their substituted node. Pending
   * expansions are marked with a null node.
   */
  std::unordered_map<Node, Node> d_cache;
  /** Number of substitutions d_cache was computed for. */
  size_t d_cache_num_substs = 0;
  /**
   * Lower bound of the node ids of all variables that were ever substituted.
   * Nodes with smaller ids cannot contain any of them.
   */
  uint64_t d_min_subst_id = UINT64_MAX;

  /**
   * Substitution epoch, incremented whenever apply() finds new candidates.
   *
   * A substitution term is fully substituted with respect to the variables
   * substituted up to the epoch it was computed in. When it is substituted
   * again, it can only contain variables of later epochs, so nodes with ids
   * below the smallest id of these variables are unchanged. This avoids
   * re-traversing (chains of) substitution terms whenever the cache is reset.
   */
  size_t d_epoch = 0;
  /**
   * Maps epoch e to the smallest id of all variables that became
   * substitution candidates in epoch e or later.
   */
  std::vector<uint64_t> d_epoch_min_id{UINT64_MAX};
  /**
   * Maps substituted variable to the latest epoch its substitution term is
   * known to be fully substituted in.
   */
  std::unordered_map<Node, size_t> d_subst_epoch;

  /**
   * Nodes occurring in the assertions of previous preprocessing calls,
   * collected on demand by occurs_in_previous(). Nodes are associated with the
   * scope level of the assertion they occur in rather than the level of the
   * scan, since scans are triggered at higher levels and would otherwise be
   * discarded and repeated on every pop.
   */
  class PreviousNodes : public backtrack::Backtrackable
  {
   public:
    PreviousNodes(backtrack::BacktrackManager* mgr) : Backtrackable(mgr) {}

    void push() override { ++d_num_levels; }
    void pop() override;

    /** @return The assertion stack index up to which assertions are scanned. */
    size_t num_scanned() const { return d_num_scanned; }

    /** Collect the nodes of all previous assertions not scanned yet. */
    void scan(const AssertionVector& assertions);

    bool contains(const Node& node) const
    {
      return d_nodes.find(node) != d_nodes.end();
    }

   private:
    struct Level
    {
      /** The scope level of the scanned assertions. */
      size_t level;
      /** Assertion stack index of the first scanned assertion of the level. */
      size_t index;
      /** Size of d_trail before the level was scanned. */
      size_t trail_size;
    };

    std::unordered_set<Node> d_nodes;
    /** The nodes of d_nodes in insertion order. */
    std::vector<std::reference_wrapper<const Node>> d_trail;
    /** One entry per scope level with scanned assertions, ordered by level. */
    std::vector<Level> d_levels;
    size_t d_num_scanned = 0;
    size_t d_num_levels  = 0;
  } d_prev_nodes;

  /** Do not substitute these consts. */
  std::unordered_set<Node> d_exclude_consts;

  struct Statistics
  {
    Statistics(util::Statistics& stats, const std::string& prefix);
    util::TimerStatistic& time_register;
    util::TimerStatistic& time_substitute;
    util::TimerStatistic& time_scan_previous;
    util::TimerStatistic& time_find_substitution;
    util::TimerStatistic& time_compute_non_overlap;
    uint64_t& num_substs;
    uint64_t& num_cycles;
    uint64_t& num_norm_eq_linear_eq;
    uint64_t& num_norm_eq_gauss_elim;
    uint64_t& num_norm_eq_bv_concat;
    uint64_t& num_norm_bv_ult;
    uint64_t& num_norm_bv_slt;
    uint64_t& num_eq_elim_extracts;
    uint64_t& num_eq_elim_extracts_substs;
    uint64_t& num_eq_elim_selects;
    uint64_t& num_eq_elim_selects_substs;
  } d_stats;
};

}  // namespace bzla::preprocess::pass
#endif
