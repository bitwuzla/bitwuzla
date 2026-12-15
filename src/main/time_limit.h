/***
 * Bitwuzla: Satisfiability Modulo Theories (SMT) solver.
 *
 * Copyright (C) 2023 by the authors listed in the AUTHORS file at
 * https://github.com/bitwuzla/bitwuzla/blob/main/AUTHORS
 *
 * This file is part of Bitwuzla under the MIT license. See COPYING for more
 * information at https://github.com/bitwuzla/bitwuzla/blob/main/COPYING
 */

#ifndef BZLA_MAIN_TIME_LIMIT_H_INCLUDED
#define BZLA_MAIN_TIME_LIMIT_H_INCLUDED

#include <cstdint>
#include <thread>

namespace bitwuzla::parser {
class Parser;
}

namespace bzla::main {

/**
 * A time limit for the process. If the time limit is reached before it is
 * cancelled, prints "unknown" (and the statistics of the given parser, if any)
 * and terminates the process with EXIT_SUCCESS.
 *
 * The time limit is cancelled by cancel() or when the object is destroyed,
 * e.g., when an exception leaves its scope. The thread that waits for the
 * time limit is owned by this object and joined on cancellation, so it never
 * outlives it.
 */
class TimeLimit
{
 public:
  /**
   * Constructor. Starts the time limit.
   * @param time_limit The time limit in milliseconds, 0 for no time limit.
   * @param parser     The parser whose statistics are printed when the time
   *                   limit is reached, nullptr to print no statistics. Must
   *                   outlive this object.
   */
  explicit TimeLimit(uint64_t time_limit,
                     bitwuzla::parser::Parser* parser = nullptr);

  /** Cancel the time limit. Has no effect if it is not active. */
  void cancel();

 private:
  /** Waits for the time limit, its destructor cancels it and joins. */
  std::jthread d_thread;
};

}  // namespace bzla::main

#endif
