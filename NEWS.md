# News

This file collects a summary of important and/or user-visible changes.

## News for version 0.11.1

- Fixed incorrect sat answers when the rewriter reached its recursion limit,
  e.g., on deep `ite` chains (#237, #238).

## News for version 0.11.0

- **Rust API**: New Rust bindings in `src/api/rust`. The crate `bitwuzla`
  provides a safe API modeled on the C++ API, built on top of the C API, and
  `libbitwuzla-sys` the raw bindings of the C API. See
  `src/api/rust/README.md` for building and usage.

- **C API**: `bitwuzla_push()` and `bitwuzla_pop()` now take the number of
  levels as `uint32_t` instead of `uint64_t`, as in the C++ and Python APIs.
  Previously, numbers of levels that do not fit into 32 bits were silently
  truncated.

- **C API**: New functions for functionality that was previously only
  available via the C++ API:
  * `bitwuzla_option_is_bool(BitwuzlaOptions*, BitwuzlaOption)`
    (`bitwuzla::Options::is_bool()`). Note that
    `bitwuzla_option_is_numeric()` also returns true for Boolean options,
    unlike `bitwuzla::Options::is_numeric()`.
  * `bitwuzla_option_from_name(BitwuzlaOptions*, const char*)`
    (`bitwuzla::Options::option()`)
  * `bitwuzla_set_option_by_name(BitwuzlaOptions*, const char*, const char*)`
    (`bitwuzla::Options::set(const std::string&, const std::string&)`)
  * `bitwuzla_options_set_args(BitwuzlaOptions*, uint32_t, const char*[])`
    (`bitwuzla::Options::set(const std::vector<std::string>&)`)
  * `bitwuzla_term_get_id(BitwuzlaTerm)` (`bitwuzla::Term::id()`) and
    `bitwuzla_sort_get_id(BitwuzlaSort)` (`bitwuzla::Sort::id()`)

  `bitwuzla_set_termination_callback()` and
  `bitwuzla_parser_set_termination_callback()` now accept `NULL` as callback
  function to disconnect the configured termination callback, like
  `configure_terminator(nullptr)` in the C++ API. Previously, `NULL` was
  rejected with an error.

- **Options**: Setting a numeric option by name with a value out of the
  option's range, e.g., via `bitwuzla::Options::set(const std::string&,
  const std::string&)` or `(set-option :verbosity 5)`, is now rejected
  instead of silently accepted. `bitwuzla::Options::set(const
  std::vector<std::string>&)` now rejects numeric values with trailing
  characters, and throws a `bitwuzla::option::Exception` instead of a
  `std::out_of_range` exception for values that do not fit into 64 bits.

## News for version 0.10.0

- The bit-vector, bit-blasting and local search support libraries
  (`libbitwuzlabv`, `libbitwuzlabb`, `libbitwuzlals`) are now part of
  `libbitwuzla` and are no longer built and installed separately.

- New option `--bv-cnf-scope` selects the assertion level at which the
  definitional clauses of AIG nodes are added in incremental mode. Clauses of
  a popped level are disabled in the SAT solver, and their AIG nodes are
  re-encoded when they are needed after the pop. By default (`adaptive`), an
  AIG node takes the highest level of its children, where inputs take the
  level their term was created at. An AIG node that is first required by an
  assertion of a pushed level but only depends on terms of lower levels thus
  keeps its clauses after the pop of that level. If most of these AIG nodes
  were not needed again after recent pops, new ones take the assertion level
  instead. The previous behavior, the level of the first assertion that
  requires the AIG node, is available via `--bv-cnf-scope=assertion`. With
  `--bv-cnf-scope=permanent`, definitional clauses are never disabled.

- Release builds configured via `configure.py` now use **link-time
  optimization** by default if the compiler generates fat objects and the
  linker supports link-time optimization, e.g., with GCC, or with Clang on
  Linux and the LLVM gold plugin or LLD, but not on macOS. It can be disabled
  via `--no-lto` and enabled via `--lto`. Installed static libraries only
  contain machine code and remain linkable without link-time optimization.

- The Bitwuzla binary of **Linux release builds** now uses the **mimalloc**
  memory allocator by default. It can be disabled via `--no-mimalloc`
  (`-Dmimalloc=disabled`) and enabled for other builds via `--mimalloc`
  (`-Dmimalloc=enabled`). The library is not affected. mimalloc uses
  transparent huge pages, which improves performance but increases memory
  usage. They can be disabled via `--no-mimalloc-thp` (`-Dmimalloc:thp=false`)
  or at runtime via environment variable `MIMALLOC_ALLOW_THP=0`.

- Improved MBQI engine by incorporating **invertibility condition-based
  instantiations** for quantified bit-vector variables. This instantiation
  strategy is based on a CEGQI-based technique presented in  
  [Aina Niemetz, Mathias Preiner, Andrew Reynolds, Clark Barrett, Cesare
   Tinelli. Solving Quantified Bit-Vectors Using Invertibility Conditions.
   CAV 2018, Springer, 2018](http://dx.doi.org/10.1007/978-3-319-96142-2_16).
  Enabled by default, can be disabled via option `--quant-ic`. This also
  addresses performance issue #209.

- Added a **preprocessing pass for quantified formulas**, enabled by default
  via option `--pp-quant`. The pass eliminates quantified variables by means of
  inverse computation, which generalizes destructive equality resolution (DER)
  to quantified bit-vector variables. It further merges alpha-equivalent
  quantified formulas, i.e., formulas that are equal up to renaming of their
  bound variables, which can be disabled separately via option
  `--pp-quant-alpha`.

- Added full support for **equality over constant arrays**, based on the
  technique presented in  
  [Mathias Preiner, Aina Niemetz, Clark Barrett. Satisfiability Modulo
   Extensional Constant Arrays. CAV 2026, Springer, 2026](
   http://dx.doi.org/10.1007/978-3-032-32526-6_2).
  This also greatly improves performance on quantified array logics.
  Note that previously, equalities over constant arrays (except for some
  special cases) were rejected as unsupported. Uninterpreted index sorts are
  not supported yet and yield `unknown` (#229).
  - New option `--adc-sat-propagator` (disabled by default) enables an
    all-different-with-collisions SAT propagator for the cardinality
    constraints generated for constant array equalities (CaDiCaL only).

- Added C++ API exception class **`bitwuzla::Unsupported`** (derived from
  `bitwuzla::Exception`), which is thrown on unsupported cases that cannot be
  detected upfront, e.g., configuring a terminator while using a SAT solver
  without terminator support. Previously, a generic `bitwuzla::Exception` was
  thrown in these cases.

- Enabling **unsat cores** or **unsat assumptions** while using **Kissat** or
  **Gimsatul** as SAT solver is now rejected with an exception when creating
  the solver instance.

- **Function sorts** are now rejected as **index** and **element sorts** of
  array sorts.

- The configured **terminator** and resource limits (`--time-limit-per`,
  `--memory-limit`) are now also honored by the MBQI sub-solver when solving
  quantified formulas.

- Fixed segfault when terms or sorts outlive their term manager (#184).

- Removed **obsolete option** `--pp-contr-ands`. This preprocessing pass was
  disabled by default and does not have an observable positive impact.

- Fixed crash on floating-point from rational conversions with a zero
  denominator, e.g., `((_ to_fp 5 11) RNE (/ 1 0))`. A zero denominator is now
  rejected with an error.

- Fixed incorrect encodings in SymFPU for some **experimental floating-point
  formats**, which could cause wrong answers, invalid models, non-termination
  or assertion failures in debug builds. Formats Float16, Float32, Float64 and
  Float128 are not affected. The bundled SymFPU subproject is now patched to
  fix these issues. When configured with `--fpexp`, Bitwuzla now always uses
  the bundled SymFPU, even if a system-wide SymFPU is installed. Existing
  checkouts of the bundled SymFPU must be updated via
  `meson subprojects update --reset symfpu`, otherwise configuring fails.
  Affected were:
  - `fp.roundToIntegral` and `to_fp` conversions from floating-point and
    signed/unsigned bit-vector terms, e.g., in `(_ FloatingPoint 3 4)` and
    `(_ FloatingPoint 3 5)`.
  - Formats with significand size <= 3, e.g., `(_ FloatingPoint 5 3)`, and
    formats with exponent size 2 and a significand size that is a power of
    two, e.g., `(_ FloatingPoint 2 4)`.

- Improved **push/pop** support in the SAT backends (CaDiCaL, CryptoMiniSat).
  Now uses activation variables to remove clauses on pop().

- Bumped **CaDiCaL** to version 3.0.1, CaDiCaL >= 3.0 is now required.
  The bundled CaDiCaL subproject is patched for use with SAT propagators and
  decision heuristics. With a system-wide CaDiCaL, these features are disabled
  (with a warning at configure time).

- Bumped **mimalloc** to version 2.5.2. This fixes an issue in mimalloc that
  prevented freed memory from being returned to the OS, which increased peak
  memory usage.

- Added **terminator support** for SAT solver **Kissat**. Configuring a
  terminator while using Kissat as SAT solver no longer raises an error.
  This requires the bundled Kissat subproject, which is patched to call the
  terminate callback. A system-wide Kissat is unpatched, terminator support
  remains disabled in that case. Existing checkouts of the bundled Kissat are
  not patched automatically and must be updated via
  `meson subprojects update --reset kissat`, otherwise the terminator is
  silently ignored.

- Reduced **CNF size** by encoding chains of AND gates as n-ary ANDs, and
  reduced the **memory footprint** of AIGs.

- **Build system**:
  - New configure option `--extra-libdir` (meson option `extra_libdirs`) for
    specifying custom install locations of CaDiCaL and Kissat, which do not
    provide a pkg-config file (#226).
  - GMP and MPFR may now be installed in different prefixes.
  - SymFPU >= 1.2.0 is now required (#228).
  - Compiler warnings from external dependencies are now suppressed (#230).
  - Bitwuzla can now be built as a Meson subproject.
  - With `--static`, the binary is now only linked statically if the
    toolchain supports static executables, otherwise it is linked dynamically
    against the static libraries (#232).

- Fixed use-after-free in the function solver (#216) and non-terminating
  normalization preprocessing (#219).

- **SMT2 parser**:
  - Fixed scoping of nested `let` binders (wrong answers, rejected valid
    inputs).
  - Numerals and decimals as terms, e.g., `(and true 5)`, are now rejected
    instead of being silently dropped or crashing (#231).
  - `reset` and `reset-assertions` now reset all parser state.
  - With `:global-declarations`, declarations are now independent of
    assertion levels; the option can only be changed at assertion level 0.
  - Sort symbols now have a separate namespace.
  - Annotation attributes other than `:named` are now ignored.
  - Quoted reserved words, e.g., `|assert|`, are now accepted as symbols.
  - Parsing terms and sorts via the API now fails after a parse error.
  - Fixed parsing of indexed bit-vector values and stack overflow on deeply
    nested array sorts, `(_ repeat 0)` is now rejected.

- **BTOR2 parser**: Fixed handling of NUL bytes and of invalid constant values.

- **Printer**: Fixed SMT2 logic detection, padding of hexadecimal values and
  handling of shadowed let bindings, and BTOR2 printing of Boolean values.

- **Command line**: Fixed crash on out-of-range values for numeric options,
  and unreliable time limit (`-t`).

- **C API**: An abort callback configured via `bitwuzla_set_abort_callback()`
  is now also called on errors raised by the parser API.

- **C++ API**: Reduced the overhead of creating and handling terms and sorts,
  which also improves parsing performance and reduces memory usage.
  `Term` and `Sort` now hold the internal node and type directly instead of
  via a `std::shared_ptr`. This changes the size of `Term` and `Sort`
  (**ABI change**), applications using the C++ API must be recompiled.

- The values of the option enums `bitwuzla::Option` and `BitwuzlaOption`
  changed due to added and removed options (**ABI change**), applications
  using the C or C++ API must be recompiled.

- **Term substitution** via `substitute_term()` and `substitute_terms()` now
  only replaces free occurrences and is capture-avoiding when substituting
  variables. Substituting the variable of a quantifier at the top of a term
  instantiates the quantifier. Lambdas are not instantiated, substituting in
  the body of a lambda beta-reduces it.

- Various fixes in the rewriter, the array, function and floating-point solvers,
  the local search engine and interpolation.

## News for version 0.9.1

- Updated SymFPU to version 1.2.0.

- Fixed issue with fp.min/fp.max handling of underspecific +/- zero case
  (#207, #208).

- Fixed issue with quantifier instantiation (#202).

- Removed obsolete option `--pp-elim-extracts`. This preprocessing pass is now
  subsumed by the variable substitution preprocessing pass.

## News for version 0.9.0

- **MPFR >= 4.2.1** is now a **required dependency**. As with GMP, it is
  required that shared/static MPFR libraries are installed **on the system**.

- Removed unreliable **GMP** fallback subproject. The build system now requires
  shared/static GMP libraries to be installed **on the system**.

- Add support for **interpolation**.  
  Bitwuzla now supports queries for a single interpolant and
  (inductive) interpolation sequences, see  
  [Aina Niemetz and Mathias Preiner. Bit-Precise Interpolation in Bitwuzla.
  TACAS 2026, Springer, 2026](http://dx.doi.org/10.1007/978-3-032-22752-2_4).
  - **Full** interpolation support for **QF_BV**.
  - **Experimental** interpolation support for **floating-point arithmetic**.
    Produced interpolants may be Bitwuzla-specific if floating-point arithmetic
    is involved as they may contain terms of solver-specific kinds that
    represent the unpacked components of floating-point constants
    (`FP_SYMFPU_EXP`, `FP_SYMFPU_SIG`, `FP_SYMFPU_SIGN`, `FP_SYMFPU_INF`
     `FP_SYMFPU_NAN`, `FP_SYMFPU_ZERO`).
  - **Partial** interpolation support for combinations with **arrays** and
    **uninterpreted functions**. Interpolation queries with A/B-mixed lemmas in
    the SAT proof core cannot be handled currently and will trigger an exception.
  - C++ API:
    - `Term get_interpolant(const std::vector<Term>&)`
    - `std::vector<Term> get_interpolants(const std::vector<std::vector<Term>>&)`
  - C API:
    - `BitwuzlaTerm bitwuzla_get_interpolant(Bitwuzla*, uint32_t, BitwuzlaTerm[])`
    - `BitwuzlaTerm* bitwuzla_get_interpolants(Bitwuzla*, uint32_t, uint32_t*, BitwuzlaTerm*[], size_t*)`
  - Python API:
    - `Term get_interpolants(self, A: list[list[Term]]) -> list[Term]`
    - `list[Term] get_interpolant(self, A: list[Term]) -> Term`

- Add support for injecting an **external SAT solver factory** via new
  constructor:
  - C++ API: `Bitwuzla(TermManager&, SatSolverFactory&, const Options&)`

- Use updated version of **SymFPU**, which addresses issues with fp.div encoding
  (issues #130 and #164).

- SMT2 parser: Add support for SMT-LIB 2.7 command `define-const`.

- Add support for configuring a **terminator** via the **parser**.
  - C++ API: `void Parser::configure_terminator(Terminator *)`
  - C API:
    - `bitwuzla_parser_set_termination_callback(BitwuzlaParser*, int32_t (*)(void*), void*)`
    - `bitwuzla_parser_get_termination_callback_state(BitwuzlaParser*)`
  - Python API:  `void Parser.configure_terminator(callable)`

- Add support for printing **BTOR2** via `--output-lang` option. Printing to
  BTOR2 supports printing of QF_ABV and QF_BV formulas only.

- Enable **incremental** support for **Kissat**.  
  *Note:* Since Kissat does not support incremental solving natively, Bitwuzla
  creates a fresh Kissat instance for each SAT query.

- Bumped **Kissat** to version 4.0.4.

- Add support for **Gimsatul** as SAT backend. Number of threads can be
  specified via `-j/--nthreads` option.  
  *Note:* Since Gimsatul does not support incremental solving natively, Bitwuzla
  creates a fresh Gimsatul instance for each SAT query.

- **Windows** compilation in **MSYS2** environment is now supported.

- Add support for linking against **mimalloc** memory allocator.

- **Diagnostic output** is now printed to **stderr** by default and can be
  configured via the options API:
    - C++ API: `Options::set_diagnostic_output_stream(std::ostream&)`
    - C API: `bitwuzla_options_set_diagnostic_output_stream(BitwuzlaOptions*, const char* filename)`
    - Python API: not supported

 - Add support for retrieving **parser statistics**.
    - C++ API: `std::map<std::string, std::string> Parser::statistics()`
    - C API: `bitwuzla_parser_get_statistics(BitwuzlaParser*, const char***, const char***, size_t*)`
    - Python API: `Parser.statistics()`

## News for version 0.8.2

- Fixed issue with model values in MBQI solver (#185).

## News for version 0.8.1

- Configuring a terminator when a SAT solver that does not have terminator
  support (CryptoMiniSat, Kissat) is configured will now raise an exception
  in `Bitwuzla::configure_terminator()` rather than at `Bitwuzla::check_sat()`.
  This is also handled correspondingly in the C and Python bindings.

- Fixed handling of non-distinct variable bindings in SMT2 parser.

- Various fixes.

## News for version 0.8.0

- **Abstraction module** (option `--abstraction`) for abstracting bit-vector
  arithmetic operators, is now enabled by default. Default minimum bit-vector
  size for abstraction (option `--abstraction-bv-size`) is now 33.

- Refactored and improved arithmetic **normalization**, fixed issue related to
  arithmetic normalization (issue #168).

- Fixed shadow handling of let bindings (issue #169).

- Bumped **CaDiCaL** to version 2.1.2.

- Added API support for **converting** a floating-point value to a Real string.
  - C++ API: `Term::fp_value_to_real_str()`
  - C API: `bitwuzla_term_fp_value_to_real_string(Bitwuzla*, BitwuzlaTerm)`
  - Python API: `Term.fp_value_to_real_str()`

- Fixed printing of `fp.to_ubv` and `fp.to_sbv` terms (#149) and quoted symbols
  (#151).

- Fixed error handling when parsing parameters of `define-fun`.

- New options to print AIG and CNF of current bit-vector abstraction.
  - `--write-aiger=<name>.[aig|aag]`: writes binary or ASCII AIGER to specified
    filename, format chosen based on suffix (`aig`: binary, `aag`: ascii).
  - `--write-cnf=<name>`: writes CNF in DIMACS format to specified filename.

## News for version 0.7.0

- Support for **experimental floating-point formats** is now **disabled** by
  default, due to known issues with experimental formats in SymFPU.
  Floating-point formats **Float16**, **Float32**, **Float64** and **Float128**
  are considered **non-experimental**, every other format is considered
  **experimental**. Support for experimental formats can be enabled via build
  configuration option `--fpexp`. Use at your own risk.

- Added option `-j`/`--nthreads` for configuring **multi-threading**. Currently,
  multi-threading is only supported **on the SAT solver level**, and only when
  CryptoMiniSat is configured as the back end SAT solver. Else, configuring
  this option it is a noop.

- Added support for **CryptoMiniSat** as back end SAT solver.

- Added API support for **simplifying terms**.
  - C++ API: `Bitwuzla::simplify(const Term&)`
  - C API: `bitwuzla_simplify_term(Bitwuzla*, BitwuzlaTerm)`
  - Python API: `Bitwuzla.simplify_term()`

- Fixed issue with model construction for arrays (issue #145).

## News for version 0.6.1

- SMT2 parser now supports non-indexed rotate operators. These operators are
  binary, with the second argument representing the number of bits to rotate by:
  - `(bvror <term> <term>)`
  - `(bvrol <term> <term>)`

- Added new CLI option `--pp-only` (preprocess only).

- C++ API: Output streams can now be configured to disable letification of
           terms when printing (letification is enabled by default).
           To disable, for `std::ostream os`, use `os << set_letify(false);`.

- Fixed BV_AND_CONCAT rewrite (issues #131 and #134).

- Fixed a GMP memory leak in the BitVector move constructor.

- Fixed errors detected with UBSan.


## News for version 0.6.0

- Added new **abstraction module** for abstracting bit-vector arithmetic
  operators, see [Aina Niemetz, Mathias Preiner and Yoni Zohar. Scalable
  Bit-Blasting with Abstractions. CAV 2024, Springer, 2024.](
  https://doi.org/10.1007/978-3-031-65627-9_9).
  Enable with option `--abstraction`, the minimum bit-width of relevant terms
  to abstract can be configured via option `--abstraction-bv-size`.

- **Quantification over array variables** now supported.

- Improved arithmetic **normalization**.

- Added new **command-line option** `--print-model`. This enables auto-printing
  of models after a satisfiable query. Must be enabled to print models for
  BTOR2 input (automatically enables `-m`). Command line option `-m`,
  `--produce-models` alone now does not print models for BTOR2 input anymore.

- Parser now allows to configure auto-printing of models (corresponding to
  command-line option `--print-model` above) via:
  - C++ API: `Parser::configure_auto_print_model(bool)`
  - C API: `bitwuzla_parser_configure_auto_print_model(BitwuzlaParser*,bool)`
  - Python API: `Parser.configure_auto_print_model(bool)`

- Bumped Kissat to version 4.0.1.

- Fixed version string generation for dev versions. Previously, git information
  that is included in the version string was not regenerated at compile time,
  only at configure time.


## News for version 0.5.0

- Fixed incorrect result with rewrite level 0 (issue #110) (missing guard,
  normalization preprocessing pass expects terms to be fully rewritten).

- Refactored **node data** storage and unique table handling, **improves**
  performance and memory footprint.

- Added support for **BTOR2 model printing**.

- Added support for querying the **parser** for declared sorts and terms.
  + C++ API:
    * New Function `Parser::get_declared_sorts()` to retrieve user-declared
      sorts (SMT-LIB: declared via `declare-sort`, BTOR2: always empty).
    * New Function `Parser::get_declared_funs()` to retrieve user-declared
      function symbols (SMT-LIB: declared via `declare-const` and `declare-fun`,
      BTOR2: inputs with a symbol).
  + C API:
    * New Function `bitwuzla_parser_get_declared_sorts(BitwuzlaParser*, size_t*)`.
    * New Function `bitwuzla_parser_get_declared_funs(BitwuzlaParser*, size_t*)`.
  + Python API:
    * New Function `Parser.get_declared_sorts()`.
    * New Function `Parser.get_declared_funs()`.

- Refactored statistics printing to not print NaN values.

- Improved logging and statistics for local search engine.

- Several improvements to build system configuration.

- Several fixes for Windows cross compilation.

## News for version 0.4.0

- Added Linux aarch64 cross-compilation support (configure flag: `--arm64`).

- Introduce **TermManager interface** for creating Term and Sort
  (**major API change**).
  + Solver and parser instances now require a term manager for initialization.
    Terms and sorts can be shared across solver/parser instances if they were
    initialized with the same term manager. The term manager is responsible for
    managing Term and Sort objects.
  + C++ API:
    * New class `TermManager` for creating Term and Sort objects.
    * Term and Sort creation function `mk_*` moved to `TermManager` class.
    * Substitution functions `substitute_term` and `substitute_terms` moved
      to `TermManager`.
    * Constructor `Bitwuzla(const Options &options)` changed to
      `Bitwuzla(TermManager&, const Options &options)`.
    * New function `Bitwuzla::term_mgr()` to retrieve configured term manager
      instance.
  + C API:
    * New functions `bitwuzla_term_manager_new()`,
      `bitwuzla_term_manager_delete` for creating and deleting term manager
      instances.
    * Function `bitwuzla_new(const BitwuzlaOptions*)` changed to
      `bitwuzla_new(BitwuzlaTermManager*, const BitwuzlaOptions*)`.
    * New function `bitwuzla_get_term_mgr(Bitwuzla*)` to retrieve configured term
      manager instance from Bitwuzla instance.
    * New reference counting interface for fine-grained resource management:
      - New function `bitwuzla_term_manager_release(BitwuzlaTermManager*)` to release all created
        terms and sorts of a term manager instance.
      - New functions `bitwuzla_term_copy(BitwuzlaTerm)` and
        `bitwuzla_term_release(BitwuzlaTerm)` for
        incrementing/decrementing BitwuzlaTerm reference counts.
      - New functions `bitwuzla_sort_copy(BitwuzlaSort)` and
        `bitwuzla_sort_release(BitwuzlaSort)` for
        incrementing/decrementing BitwuzlaSort reference counts.
  + Python API:
    * New class `TermManager` for creating Term and Sort objects.
    * Term and Sort creation function `mk_*` moved to `TermManager` class.
    * Substitution functions `substitute_term` and `substitute_terms` moved
      to `TermManager`.
    * Constructor `Bitwuzla(Options)` changed to
      `Bitwuzla(TermManager, Options)`.
    * New function `Bitwuzla::term_mgr()` to retrieve configured term manager
      instance.


- Refactor **parser interface** to allow parsing from string inputs.
  + A parser instance is not tied to an input file anymore.
  + Added support for parsing from string inputs.
  + Added support for parsing terms and sorts from string inputs.
  + Interface for parsing functions now returns `bool` instead of string.
  + C++ API:
    * Constructor `Parser(Options&, const std::string&, const std::string&, std::ostream*)`
      changed to `Parser(TermManager&, Options&, const std::string&, std::ostream*)`
    * Function `std::string Parser::parse(bool)` changed to
      `void Parser::parse(const std::string, bool, bool)`
      and now throws an exception on error. It now also supports parsing from
      string input.
    * New Function `void Parser::parse(const std::string&, std::istream&, bool)`
      allows parsing from an already open input stream and now throws an
      exception on error. This function is not limited to input files but also
      supports parsing from `std::cin` and strings.
    * New function `bitwuzla::Term parse_term(const std::string&)` to
      parse a term from string.
    * New function `bitwuzla::Sort parse_sort(const std::string&)` to
      parse a sort from string.
    * New `bitwuzla::parser::Exception` (derived from `bitwuzla::Exception`)
      which is thrown on parse error.
  + C API:
    * Function `BitwuzlaParser* bitwuzla_parser_new(BitwuzlaOptions*, const char*, FILE*, const char*, uint8_t, const char*)`
      changed to `BitwuzlaParser* bitwuzla_parser_new(BitwuzlaTermManager*, BitwuzlaOptions*, const char*, uint8_t, const char*)`.
    * Function `const char* bitwuzla_parser_parse(BitwuzlaParser*, bool)`
      changed to `void bitwuzla_parser_parse(BitwuzlaParser*, const char*, bool, bool, const char*)`.
    * New function `const char* bitwuzla_parser_get_error_msg(BitwuzlaParser*)`
      to query error message.
    * New function `BitwuzlaTerm bitwuzla_parser_parse_term(BitwuzlaParser*, const char*, const char*)`
      to parse a term from string.
    * New function `BitwuzlaSort bitwuzla_parser_parse_sort(BitwuzlaParser*, const char*, const char*)`
      to parse a sort from string.
  + Python API:
    * Class `Parser` is now constructed from options, a language and a base
      for the string representation of bit-vector values (does not require
      an input file name anymore).
    * Function `Parser.parse(self, parse_only: bool) -> str` changed to
      `Parser.parse(self, infile_name, parse_only: bool, parse_file: bool) -> bool`.
    * New function `parse_term(self, iinput) -> Term` to parse term from string.
    * New function `parse_sort(self, iinput) -> Sort` to parse sort form string.

## News for version 0.3.2

- Fix special case handling for equality over constant arrays.

## News for version 0.3.1

- Added option `-M`/`--memory-limit` to set memory limit.

- Printer: Fix printing of empty formulas.

- SMT2 Parser: Fix error handling for indexed bit-vector values.

- Allow special case for equality over constant arrays. This is part of
  ongoing work towards generally allowing equality over constant arrays.

## News for version 0.3.0

- Added support for bit-vector overflow operator `bvnego`.

- Added `--lang` option for specifying input language.

- Added Windows cross-compilation support (configure flag: `--win64`).

- Python API changes:
    * Simplified Function `mk_bv_value(sort: Sort, value, uint8_t base = 2)`,
      changed to `mk_bv_value(sort: Sort, value, *args)` to allow, e.g.,
      `mk_bv_value(s, 2)` to create a bit-vector value representation `2`
      of sort `s` instead of `mk_bv_value(s, 2, 10)`.
    * Added support for term substitution via functions `substitute_term()` and
      `substitute_terms()`.

- C API changes:
    * Functions `bitwuzla_substitute_term()` and `bitwuzla_substitute_terms()`
      do not require the (previously already unused) `Bitwuzla*` argument
      anymore.
      - `bitwuzla_substitute_term(Bitwuzla*, BitwuzlaTerm, size_t, BitwuzlaTerm[], BitwuzlaTerm[])`
        changed to
        `bitwuzla_substitute_term(BitwuzlaTerm, size_t, BitwuzlaTerm[], BitwuzlaTerm[])`
      - `bitwuzla_substitute_terms(Bitwuzla*, BitwuzlaTerm[], size_t, BitwuzlaTerm[], BitwuzlaTerm[])`
        changed to
        `bitwuzla_substitute_term(BitwuzlaTerm[], size_t, BitwuzlaTerm[], BitwuzlaTerm[])`

- Internally, options now have a notion of "user configured". If an option was
  configured by the user, it will not be reconfigured internally. Previously,
  we did not reconfigure any options, but now we set defaults in case the BV
  solver is configured in "preprop" mode.

## News for version 0.2.0

- Python API changes:
    * New function `Bitwuzla.print_formula()` returns the current input formula
      as a string in the given format (currently, as in the C++/C APIs, only
      SMT-LIB2 is supported). This function can optionally be configured with
      a bv output number format.
    * Enum values for Kind, Result and RoundingMode can now be converted to
      their string representation via str().
    * Added support for input file parsing.
    * New function `Options.is_valid()` allows to query if a given options
      name is valid.
    * `Term.value()` now allows to retrieve FP values as a list of sign,
      exponent and significand bit-vector strings.
    * New function `Bitwuzla::statistics()` allows to retrieve the current
      statistics as a dictionary that maps statistic name to value (strings).

- Bitwuzla now supports configuring the output number format for bit-vector
  values. This is configured via the CLI option `--bv-output-format`, or
  via the output stream modifier `bitwuzla::set_bv_format` when printing
  bit-vector values via the API.
  * C API changes:
    - `bitwuzla_term_value_get_str(BitwuzlaTerm, uint8_t)` changed to  
      `bitwuzla_term_value_get_str(BitwuzlaTerm)`:  
      The parameter to configure the bv output number format when getting the
      string representation of a term is now dropped to simplify the default
      case. New API function
      `bitwuzla_term_value_get_str_fmt(BitwuzlaTerm, uint8_t)`
      now offers the previous behavior of this function.
    - New API function `bitwuzla_term_to_string_fmt(BitwuzlaTerm, uint8_t)`
      allows to configure the bv output number format when getting the
      string representation of a term.
    - New API function `bitwuzla_term_print_fmt(BitwuzlaTerm, FILE*, uint8_t)`  
      allows to configure the bv output number format when printing terms.
      Function `bitwuzla_term_print(BitwuzlaTerm)` remains unchanged and, as
      previously, defaults to binary bit-vector output format.
    - `bitwuzla_term_print_formula(Bitwuzla*, const char*, FILE*)` changed to  
      `bitwuzla_term_print_formula(Bitwuzla*, const char*, FILE*, uint8_t)`:  
      The bv output number format when printing the currently asserted input
      formula can now be configured via (new, required)
      parameter `uint8_t base`.
    - `bitwuzla_parser_new(BitwuzlaOptions*, const char*, FILE*, const char*)`
       changed to  
      `bitwuzla_parser_new(BitwuzlaOptions*, const char*, FILE*, const char*,
          uint8_t, const char*)`  
      `BitwuzlaParser` is now configured with a bv output number format
      (when printing model values) via (new, required) parameter `uint8_t base`,
      and the name of the output file (`<stdout>` to use `stdout`) via (new,
      required) parameter `const char* outfile_name`.
    - Renamed `BitwuzlaOptionInfo.desc` to `description` for consistency
      between C and C++ API.
  * C++ API changes:
    - New stream modifier `set_bv_format(uint8_t)` allows to configure the
      output number format of bit-vector values of any output stream.
    - `Term::str()` now takes an optional parameter `uint8_t base` (default:
       binary) to configure the bv output number format in the string
       representation of the term.
    - `bitwuzla::Parser` can now be configured with an output stream.
  * Python API changes:
    - New function `Term.str()`, which takes an optional parameter `base`
      (default: binary) to configure the bv output number format in the string
      representation of the term. Function `Term.__str__()` uses default binary
      bv output number format.

- The SMT2 parser is now less restrictive with respect to setting *unsupported
  options* and using *unsupported annotation attributes*. This is now ignored
  (with a warning at verbosity level > 0) rather than rejected with an error.

- Added command line option -t/--time-limit for specifying a time limit for
  the overall runtime of the binary.

- Added library option -T/--time-limit-per for specifying a time limit per
  satisfiability check.

- Command line option --verbose renamed to --verbosity for consistency with
  option kind.

## News for version 0.1.1.

Various fixes.

## News for version 0.1.0 since commit 1230d80

Bitwuzla release 0.1.0 is a complete from-scratch rewrite in C++.

A comprehensive **system description** was presented at CAV 2023:  
[Aina Niemetz and Mathias Preiner. Bitwuzla. CAV 2023, Springer, 2023.](
 https://doi.org/10.1007/978-3-031-37703-7_1)

Bitwuzla now provides a C++ API as its main API, with a Python and C API
based on top of it. Compared to commit
[1230d80](https://github.com/bitwuzla/bitwuzla/commit/1230d80),
the C API has been slightly simplified and refactored. All three APIs can be
considered largely stable, and will be locked in for release 1.0.

The most notable user-visible changes are listed below.

### Build System

- Bitwuzla now uses [meson](https://mesonbuild.com/) as build system.

### Input Languages

- Bitwuzla supports [SMT-LIB v2](https://smt-lib.org) and
  [BTOR2](https://github.com/Boolector/btor2tools) as input languages.
  Support for BTOR has been dropped.

### Term/Sort Handling and Multiple Solver Instances

- Terms and sorts are now independent from a solver instance and can be shared
  across instances.

### Configuration Options

- Incremental solving is now always enabled and thus option `INCREMENTAL`
  is removed.

- SMT-LIB option `:produce-unsat-assumptions` was previously always enabled,
  but must now be explicitly enabled via option `PRODUCE_UNSAT_ASSUMPTIONS`.

- Option `SAT_ENGINE` has been renamed to `SAT_SOLVER`.

- Option `RW_LEVEL` has been renamed to `REWRITE_LEVEL`.

- Bitwuzla solver instances are created from an options instance, and this
  options instance must be configured prior to creating the solver instance.
  After creating the solver instance, configuration options are frozen.

### Preprocessing

- Preprocessing API calls do not return a result anymore (`bitwuzla_simplify`
  in the C API, `Bitwuzla::simplify` in the  C++ API, `Bitwuzla.simplify`
  in the Python API).

- Preprocessin is now *fully incremental*. All preprocessing passes are applied
  to the current set of assertions, from all assertion levels (including
  assumptions), and simplifications derived from lower levels are applied to
  all assertions of higher levels.

### C API

- A `Bitwuzla` instance is now created from a `BitwuzlaOptions` instance, which
  must be configured prior to creating the solver instance. `Bitwuzla` and
  `BitwuzlaOptions` instances are created and deleted via:
  + `bitwuzla_options_new()`
  + `bitwuzla_options_delete(BitwuzlaOptions*)`
  + `bitwuzla_new(BitwuzlaOptions*)`
  + `bitwuzla_delete(Bitwuzla*)` (as before)

- `BitwuzlaTerm` is now a `uint64_t` instead of an anonymous struct.

- `BitwuzlaSort` is now a `uint64_t` instead of an anonymous struct.

- All functions with `const BitwuzlaTerm*` and `const BitwuzlaSort*` as
  arguments, now take `BitwuzlaTerm` and `BitwuzlaSort` as arguments.

- struct `BitwuzlaOptionInfo`:
  + struct `string` has been renamed to `mode`
  + The following fields in struct `numeric` have been renamed:
    * `cur_val` to `cur`
    * `def_val` to `dflt`
    * `min_val` to `min`
    * `max_val` to `max`
  + The following fields in struct `string` (now `mode`) have been renamed:
    * `cur_val` to `cur`
    * `def_val` to `dflt`
    * `num_values` to `num_modes`
    * `values` to `modes`

- Functions to set and get options (and option info data) changed their
  signature and/or have been renamed. In particular, they now take a
  `BitwuzlaOptions*` instead of `Bitwuzla*` as argument:
  + Create options instance with `bitwuzla_options_new()`
  + Delete options instance with `bitwuzla_options_delete(BitwuzlaOptions*)`
  + `uint32_t bitwuzla_get_option(Bitwuzla*, BitwuzlaOption)` changed to  
    `uint64_t bitwuzla_get_oiption(BitwuzlaOptions, BitwuzlaOption)`
  + `const char* bitwuzla_get_option_str(Bitwuzla*, BitwuzlaOption)` changed to  
    `const char* bitwuzla_get_oiption(BitwuzlaOptions, BitwuzlaOption)`
  + `bitwuzla_set_option(Bitwuzla*, BitwuzlaOption, uint32_t)` changed to  
    `bitwuzla_set_option(BitwuzlaOptions*, BitwuzlaOption, uint64_t)`
  + `bitwuzla_set_option_str(Bitwuzla*, BitwuzlaOption, const char*)` changed to  
    `bitwuzla_set_option_mode(BitwuzlaOptions, BitwuzlaOption, const char*)`
  + `bitwuzla_get_option_info(Bitwuzla*, BitwuzlaOption, BitwuzlaOptionInfo*)`
     changed to  
    `bitwuzla_get_option_info(BitwuzlaOptions*, BitwuzlaOption, BitwuzlaOptionInfo*)`

- The following kinds (enum `BitwuzlaKind`) have been renamed:
  + `BITWUZLA_KIND_CONST` to `BITWUZLA_KIND_CONSTANT`
  + `BITWUZLA_KIND_VAL`   to `BITWUZLA_KIND_VALUE`
  + `BITWUZLA_KIND_VAR`   to `BITWUZLA_KIND_VARIABLE`
  + `BITWUZLA_KIND_FP_EQ` to `BITWUZLA_KIND_FP_EQUAL`

- enum `BitwuzlaBVBase` has been removed and replaced with `uint8_t` in
  { 2, 10, 16 }. The signatures of the following functions has changed:
  + `bitwuzla_mk_bv_value(Bitwuzla*, const BitwuzlaSort*, const char*, BitwuzlaBVBase)`
     has changed to
    `bitwuzla_mk_bv_value(BitwuzlaSort, const char*, uint8_t)`

- The following API functions have been renamed:
  + `bitwuzla_mk_fp_value_from_real` to `bitwuzla_mk_fp_from_real`
  + `bitwuzla_mk_fp_value_from_rational` to `bitwuzla_mk_fp_from_rational`
  + `bitwuzla_dump_formula` to `bitwuzla_print_formula`
  + `bitwuzla_sort_dump` to `bitwuzla_print_sort`
  + `bitwuzla_term_dump` to `bitwuzla_print_term`

- `bitwuzla_print_formula` currently only supports printing the current input
  formula in SMT-LIB format. Support for printing the circuit representation of
  the (bit-vector abstraction) of the current input formula in AIGER format
  as well as printing its CNF representation are planned.

- `bitwuzla_term_print` and `bitwuzla_sort_print` allow printing terms and sorts
   in SMT-LIB format only (previously, via `bitwuzla_term_dump` and
   `bitwuzla_sort_dump`, it was also possible to print them in the now
   unsupported BTOR format).

- The following API functions changed their signature:
  + All `bitwuzla_mk_*` functions do not require `Bitwuzla*` as argument anymore.
  + `bitwuzla_push(Bitwuzla*, uint32_t)` changed to
    `bitwuzla_push(Bitwuzla*, uint64_t)`
  + `bitwuzla_pop(Bitwuzla*, uint32_t)` changed to
    `bitwuzla_pop(Bitwuzla*, uint64_t)`
  + `bitwuzla_get_unsat_assumptions` now returns a `BitwuzlaTerm*` instead of
    `const BitwuzlaTerm**`
  + `bitwuzla_get_unsat_core` now returns a `BitwuzlaTerm*` instead of
    `const BitwuzlaTerm**`
  + `bitwuzla_sort_get_fun_get_domain_sorts` now returns a `BitwuzlaTerm*`
    instead of `const BitwuzlaTerm**`
  + `BitwuzlaResult simplify(Bitwuzla*)` changed to `void simplify(Bitwuzla*)`

- Removed support for `bitwuzla_assume`, solving under assumptions is now
  available via new API function
  `bitwuzla_check_sat_assuming(Bitwuzla*, uint32_t, BitwuzlaTerm[])`

- Removed support for obsolete functions
  + `bitwuzla_fixate_assumptions`
  + `bitwuzla_reset_assumptions`

- Removed support for `bitwuzla_term_set_symbol`

- Removed support for `bitwuzla_get_array_value`, use `bitwuzla_get_value` in
  combination with `bitwuzla_term_value_get_*` instead

- Removed support for `bitwuzla_get_bv_value`, use `bitwuzla_get_value` in
  combination with `bitwuzla_term_value_get_str` instead

- Removed support for `bitwuzla_get_fp_value`, use `bitwuzla_get_value` (in
  combination with `bitwuzla_term_value_get_str`) or
  `bitwuzla_term_value_get_fp_ieee` instead

- Removed support for `bitwuzla_get_fun_value`, use `bitwuzla_get_value` in
  combination with `bitwuzla_term_value_get_*` instead

- Renamed `bitwuzla_get_rm_value` to `bitwuzla_term_value_get_rm`, now returns
  a `BitwuzlaRoundingMode` instead of `const char*`. For a string
  representation, use `bitwuzla_get_value` in combination with
  `bitwuzla_term_value_get_str`.

- Removed support for `bitwuzla_print_model`, see `examples/c/quickstart.c` for
  an example of how to print the model.

- Removed support for `bitwuzla_reset`, discard current Bitwuzla instance and
  create new instance (with a new options instance) instead. Note: terms and
  sorts are not associated with a solver instance and will not be released when
  the current instance is released. See `examples/c/reset.c` for an example of
  how to reset a solver instance.

- SMT-LIB command `reset-assertions` is similarly simulated via discarding the
  current Bitwuzla instance and creating new instance with the same options
  instance instead. Note: terms and sorts are not associated with a solver
  instance and will not be released when the current instance is released.
  See `examples/c/reset_assertions.c` for an example of how to realize
  SMT-LIB command `reset-assertions`.

- The following parse functions are replaced by the new parser API (see below):
  + `bitwuzla_parse`
  + `bitwuzla_parse_format`

- New API functions:
  + `bitwuzla_option_is_numeric(BitwuzlaOptions*, BitwuzlaOption)`
  + `bitwuzla_option_is_mode(BitwuzlaOptions*, BitwuzlaOption)`
  + `bitwuzla_check_sat_assuming(Bitwuzla*, uint32_t, BitwuzlaTerm[])`
  + `bitwuzla_term_value_get_bool(BitwuzlaTerm)`
  + `bitwuzla_term_value_get_str(BitwuzlaTerm, uint8_t)`
  + `bitwuzla_term_value_get_rm(BitwuzlaTerm)`
  + `bitwuzla_term_to_string(BitwuzlaTerm term)`
  + `bitwuzla_sort_to_string(BitwuzlaSort sort)`
  + `bitwuzla_mk_uninterpreted_sort()`
  + `bitwuzla_sort_is_uninterpreted()`
  + `bitwuzla_term_is_uninterpreted()`
  + `bitwuzla_sort_get_uninterpreted_symbol(BitwuzlaSort)`
  + `bitwuzla_get_statistics()`

### Python API

- Module renamed to `bitwuzla` from `pybitwuzla`
- Functions and classes now reflect the functionality of the new C++ API

### Parser API

Bitwuzla now provides a clean C and C++ API for parsing input files. This API
will be extended with support for parsing terms and sorts from strings in the
future. Python bindings for the parser API will be made available in the future.

The C parser API is available at `include/bitwuzla/c/parser.h` and the C++
parser API is available at `include/bitwuzla/cpp/parser.h`.
