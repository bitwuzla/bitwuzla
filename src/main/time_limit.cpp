/***
 * Bitwuzla: Satisfiability Modulo Theories (SMT) solver.
 *
 * Copyright (C) 2023 by the authors listed in the AUTHORS file at
 * https://github.com/bitwuzla/bitwuzla/blob/main/AUTHORS
 *
 * This file is part of Bitwuzla under the MIT license. See COPYING for more
 * information at https://github.com/bitwuzla/bitwuzla/blob/main/COPYING
 */

#include "main/time_limit.h"

#include <pthread.h>  // Required for workaround

#include <chrono>
#include <condition_variable>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <stop_token>

#include "bitwuzla/cpp/parser.h"

namespace bzla::main {

// Workaround for condition variables in glibc < 2.34 to avoid segfault before
// exiting: https://gcc.gnu.org/bugzilla/show_bug.cgi?id=58909
void
pthread_cond_var_bug_workaround()
{
  pthread_cond_t c;
  pthread_mutex_t mt;
  pthread_condattr_t ca;
  struct timespec ts;
  pthread_cond_signal(&c);
  pthread_cond_init(&c, &ca);
  pthread_cond_destroy(&c);
  pthread_cond_timedwait(&c, &mt, &ts);
  pthread_cond_wait(&c, &mt);
}

namespace {

[[noreturn]] void
timeout_reached(bitwuzla::parser::Parser* parser)
{
  std::cout << "unknown" << std::endl;
  if (parser != nullptr)
  {
    auto bitwuzla = parser->bitwuzla();
    if (bitwuzla != nullptr)
    {
      auto stats = bitwuzla->statistics();
      stats.merge(parser->statistics());
      for (auto& [name, val] : stats)
      {
        std::cout << name << ": " << val << std::endl;
      }
    }
  }
  std::_Exit(EXIT_SUCCESS);
}

void
wait_for_time_limit(std::stop_token stop_token,
                    uint64_t time_limit,
                    bitwuzla::parser::Parser* parser)
{
  // Only this thread waits on the condition variable. It is woken up by a
  // stop request (cancellation), which wait_for() handles together with
  // spurious wakeups, and otherwise returns when the time limit is reached.
  std::mutex mutex;
  std::condition_variable_any cv;
  std::unique_lock<std::mutex> lock(mutex);
  cv.wait_for(lock, stop_token, std::chrono::milliseconds(time_limit), [] {
    return false;
  });
  if (!stop_token.stop_requested())
  {
    timeout_reached(parser);
  }
}

}  // namespace

TimeLimit::TimeLimit(uint64_t time_limit, bitwuzla::parser::Parser* parser)
{
  if (time_limit > 0)
  {
    d_thread = std::jthread([time_limit, parser](std::stop_token stop_token) {
      wait_for_time_limit(stop_token, time_limit, parser);
    });
  }
}

void
TimeLimit::cancel()
{
  if (d_thread.joinable())
  {
    d_thread.request_stop();
    d_thread.join();
  }
}

}  // namespace bzla::main
