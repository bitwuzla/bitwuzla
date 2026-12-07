/***
 * Bitwuzla: Satisfiability Modulo Theories (SMT) solver.
 *
 * Copyright (C) 2022 by the authors listed in the AUTHORS file at
 * https://github.com/bitwuzla/bitwuzla/blob/main/AUTHORS
 *
 * This file is part of Bitwuzla under the MIT license. See COPYING for more
 * information at https://github.com/bitwuzla/bitwuzla/blob/main/COPYING
 */

#ifndef BZLA_SOLVER_SOLVER_ENGINE_H_INCLUDED
#define BZLA_SOLVER_SOLVER_ENGINE_H_INCLUDED

#include "backtrack/assertion_stack.h"
#include "backtrack/backtrackable.h"
#include "backtrack/object.h"
#include "backtrack/pop_callback.h"
#include "backtrack/unordered_map.h"
#include "backtrack/unordered_set.h"
#include "node/node.h"
#include "rewrite/rewriter.h"
#include "solver/array/array_solver.h"
#include "solver/bv/bv_solver.h"
#include "solver/fp/fp_solver.h"
#include "solver/fun/fun_solver.h"
#include "solver/quant/quant_solver.h"
#include "solver/result.h"
#include "solver/solver_state.h"
#include "util/statistics.h"

namespace bzla {

class SolvingContext;
class Env;

namespace abstract {
class AbstractionModule;
}

class ComputeValueException : public std::exception
{
 public:
  ComputeValueException(const Node& node) : d_node(node) {}

  const Node& node() const { return d_node; }

 private:
  Node d_node;
};

class SolverEngine
{
  friend SolvingContext;
  friend SolverState;

 public:
  SolverEngine(SolvingContext& context);
  ~SolverEngine();

  /**
   * Solve current set of assertions.
   *
   * @note Should only be called by SolvingContext, hence the friend
   *       declaration.
   */
  Result solve();

  /** Get value of given term. Queries corresponding solver for value. */
  Node value(const Node& term);

  /** Get unsat core of last solve() call. */
  void unsat_core(std::vector<Node>& core) const;

  /**
   * Get interpolant I of a formulas A and B such that
   * (and A B) is unsat and (=> A I) and (=> I (not B)) are valid.
   *
   * For computing the interpolant, we require that the satisfiability of
   * (and A B) has been determined as unsat. That is,
   *   - A and B must have been asserted
   *   - and its satisfiability must have been determined via solve() as unsat
   *     before calling this function.
   *
   * @param ppA The set of formulas A, given as preprocessed assertions.
   * @param ppB The set of formulas B, given as preprocessed assertions.
   */
  Node interpolant(const std::unordered_set<Node>& ppA,
                   const std::unordered_set<Node>& ppB);

  /**
   * Add a lemma.
   * @note A solver is not allowed to send duplicate lemmas.
   * @param lemma The lemma.
   * @return True if the lemma was added (duplicates are not added).
   */
  bool lemma(const Node& lemma);

  void register_eq_heuristic(const std::vector<Node>& nodes);
  void register_distinct_heuristic(const std::vector<Node>& nodes);


  /** Ensure that we have model values for given terms. */
  Result ensure_model(const std::vector<Node>& terms);

  /** Print statistics line. */
  void print_statistics();

  /** @return Solver engine backtrack manager. */
  backtrack::BacktrackManager* backtrack_mgr();

  /** @return The associated bit-vector solver instance. */
  const bv::BvSolver& bv_solver() const { return d_bv_solver; }
  /** @return The associated floating-point solver instance. */
  const fp::FpSolver& fp_solver() const { return d_fp_solver; }
  /** @return The associated abstraction module, nullptr if disabled. */
  abstract::AbstractionModule* abstraction_module() const { return d_am.get(); }

  const backtrack::unordered_set<Node>& lemma_cache() const
  {
    return d_lemma_cache;
  }

 private:
  void check_distinct_n();

  /** Synchronize d_backtrack_mgr up to given level. */
  void sync_scope(size_t level);

  /**
   * Process current set of assertions via process_assertion().
   */
  void process_assertions();

  /**
   * Processes given assertion and distributes reachable theory leafs to
   * solvers.
   */
  void process_assertion(const Node& assertion, bool top_level, bool is_lemma);

  /**
   * Traverse term and register terms to corresponding solvers.
   */
  void process_term(const Node& term);

  /** Returns true if term was registered to the corresponding theory solver. */
  bool registered(const Node& term) const;

  /** Process lemmas added via lemma(). */
  void process_lemmas();

  /** Compute value for given term. */
  Node _value(const Node& term);

  /** Cache value for given term. */
  void cache_value(const Node& term, const Node& value);

  /** Get cached model value for given term. */
  const Node& cached_value(const Node& term) const;

  /**
   * Get cached model value for given term, normalized if it is a store. Store
   * values are stores over the values of their children. They are normalized
   * where a canonical value is required, i.e., for equalities, constant array
   * elements and the returned value, and for selects and function arguments,
   * which then reuse memoized normalized values.
   */
  Node normalized_value(const Node& term);

  /**
   * Compute the assertion level a term is associated with.
   * Used to encode lemma terms at the level of their dependencies, rather than
   * at the current top assertion level.
   */
  uint32_t term_level(const Node& term);

  /** Record unsupported message, see SolverState::mark_unsupported(). */
  void mark_unsupported(const std::string& msg);

  /**
   * @return The user scope level the node with given id was created at. Node
   *         ids are increasing, nodes created before the push of a scope that
   *         is still active belong to a lower level.
   */
  uint32_t creation_level(uint64_t id) const;

  /**
   * Records the node id counter at the push of each user scope. Registered with
   * the backtrack manager of the solving context, which is pushed on each user
   * push, whereas d_backtrack_mgr is synced lazily.
   */
  class CreationLevels : public backtrack::Backtrackable
  {
   public:
    CreationLevels(backtrack::BacktrackManager* mgr, const NodeManager& nm)
        : backtrack::Backtrackable(mgr), d_nm(nm)
    {
    }
    void push() override;
    void pop() override { d_ids.pop_back(); }
    /** @return The number of active scopes pushed before node `id`. */
    uint32_t level(uint64_t id) const;

   private:
    const NodeManager& d_nm;
    std::vector<uint64_t> d_ids;
  };

  /** Counter for how often a statistics line was printed. */
  uint64_t d_num_printed_stats = 0;

  /**
   * Model value cache for _value(). Store values are not normalized, see
   * normalized_value().
   */
  std::unordered_map<Node, Node> d_value_cache;

  /** Associated solving context. */
  SolvingContext& d_context;

  /** Solver engine backtrack manager. */
  backtrack::BacktrackManager d_backtrack_mgr;
  /** Callback to sync with solving context backtrack manager on pop(). */
  backtrack::PopCallback d_pop_callback;
  /** Assertion view of unprocessed assertions. */
  backtrack::AssertionView& d_assertions;
  /** Assertion cache used by process_assertion(). */
  backtrack::unordered_set<Node> d_register_assertion_cache;
  /**
   * Term cache used by process_term(). Maps registered term to the assertion
   * level at which the term was first registered.
   */
  backtrack::unordered_map<Node, uint32_t> d_register_term_cache;
  /**
   * Cached term level computations. An entry is present iff the level has been
   * fully computed.
   */
  backtrack::unordered_map<Node, uint32_t> d_term_level_cache;
  backtrack::vector<Node> d_distinct_n;

  /** Lemmas added via lemma(). */
  std::vector<Node> d_lemmas;
  /** Indicates whether new terms were registered while solving. */
  bool d_new_terms_registered = false;
  /** Lemma cache. */
  backtrack::unordered_set<Node> d_lemma_cache;
  /** First message passed to mark_unsupported() in scope, empty if none. */
  backtrack::object<std::string> d_unsupported;
  /** Tracks the creation level of nodes, see creation_level(). */
  CreationLevels d_creation_levels;

  /** Result of latest solve() call. */
  Result d_sat_state;

  /** Indicates whether solver engine is currently in solving loop. */
  bool d_in_solving_mode;

  struct Statistics
  {
    Statistics(util::Statistics& stats, const std::string& prefix);
    uint64_t& num_lemmas;
    uint64_t& num_lemmas_array;
    uint64_t& num_lemmas_fp;
    uint64_t& num_lemmas_fun;
    uint64_t& num_lemmas_quant;
    uint64_t& num_lemmas_abstr;
    uint64_t& num_lemmas_distinctn;
    util::TimerStatistic& time_register_term;
    util::TimerStatistic& time_solve;
  } d_stats;

  /** Environment. */
  Env& d_env;
  /** Logger instance. */
  util::Logger& d_logger;

  /** Solver state. */
  SolverState d_solver_state;

  /** Theory solvers. */
  bv::BvSolver d_bv_solver;
  fp::FpSolver d_fp_solver;
  fun::FunSolver d_fun_solver;
  array::ArraySolver d_array_solver;
  quant::QuantSolver d_quant_solver;

  /** Abstraction module. */
  std::unique_ptr<abstract::AbstractionModule> d_am;
};

}  // namespace bzla

#endif
