/***
 * Bitwuzla: Satisfiability Modulo Theories (SMT) solver.
 *
 * Copyright (C) 2022 by the authors listed in the AUTHORS file at
 * https://github.com/bitwuzla/bitwuzla/blob/main/AUTHORS
 *
 * This file is part of Bitwuzla under the MIT license. See COPYING for more
 * information at https://github.com/bitwuzla/bitwuzla/blob/main/COPYING
 */

#include <bitwuzla/cpp/bitwuzla.h>
#include <bitwuzla/cpp/parser.h>

#include <iostream>

#include "main/error.h"
#include "main/options.h"
#include "main/time_limit.h"

using namespace bzla::main;

int32_t
main(int32_t argc, char* argv[])
{
  bitwuzla::Options options;
  bitwuzla::TermManager tm;

  std::vector<std::string> args;
  bzla::main::Options main_options =
      bzla::main::parse_options(argc, argv, args);

  try
  {
    options.set(args);

    if (main_options.print_unsat_core)
    {
      options.set(bitwuzla::Option::PRODUCE_UNSAT_CORES, 1);
    }
    if (main_options.print_model)
    {
      options.set(bitwuzla::Option::PRODUCE_MODELS, 1);
    }

    std::cout << bitwuzla::set_bv_format(main_options.bv_format);
    std::cout << bitwuzla::set_letify(!main_options.print_no_letify);
    bitwuzla::parser::Parser parser(
        tm, options, main_options.language, &std::cout);
    parser.configure_auto_print_model(main_options.print_model);
    // Declared after the parser, which it accesses when the time limit is
    // reached, so that it is destroyed (and cancelled) first. This also cancels
    // the time limit if parsing throws, before the error is reported.
    TimeLimit time_limit(main_options.time_limit,
                         main_options.print_statistics ? &parser : nullptr);
    parser.parse(
        main_options.infile_name,
        main_options.print || main_options.pp_only || main_options.parse_only);
    time_limit.cancel();
    auto bitwuzla = parser.bitwuzla();

    if (main_options.pp_only)
    {
      bitwuzla->simplify();
    }
    if (main_options.print)
    {
      if (!main_options.parse_only && !main_options.pp_only)
      {
        bitwuzla->simplify();
      }
      bitwuzla->print_formula(std::cout, main_options.output_lang);
    }

    if (main_options.print_unsat_core)
    {
      bitwuzla->print_unsat_core(std::cout);
    }

    if (options.get(bitwuzla::Option::VERBOSITY)
        || main_options.print_statistics)
    {
      auto& os   = parser.diagnostic_output_stream();
      auto stats = bitwuzla->statistics();
      stats.merge(parser.statistics());
      for (auto& [name, val] : stats)
      {
        os << name << ": " << val << std::endl;
      }
    }
#ifdef NDEBUG
    // Exit without destroying the parser, which destroys the solver and all
    // terms. This is not required since the process terminates anyway, and
    // costly for large inputs. Builds with assertions still destroy it to
    // check teardown.
    std::exit(EXIT_SUCCESS);
#endif
  }
  catch (const bitwuzla::parser::Exception& e)
  {
    Error() << e.msg();
  }
  catch (const bitwuzla::Exception& e)
  {
    //// Remove the "invalid call to '...', prefix
    if (e.msg().find("invalid call") == 0)
    {
      const std::string& msg = e.msg();
      size_t pos             = msg.find("', ");
      Error() << msg.substr(pos + 3);
    }
    else
    {
      Error() << e.msg();
    }
  }
  std::exit(EXIT_SUCCESS);
}
