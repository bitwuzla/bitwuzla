fs = import('fs')
version=fs.read('../VERSION').strip()

compiler = meson.get_compiler('cpp')
conf_data = configuration_data()
conf_data.set('version', version)
conf_data.set('compiler', compiler.version())
configure_file(input: 'build.hpp.in',
               output: 'build.hpp',
               configuration: conf_data)

sources = [
  'analyze.cpp',
  'arena.cpp',
  'assume.cpp',
  'averages.cpp',
  'backbone.cpp',
  'backtrack.cpp',
  'backward.cpp',
  'bins.cpp',
  'block.cpp',
  'ccadical.cpp',
  'checker.cpp',
  'clause.cpp',
  'collect.cpp',
  'compact.cpp',
  'condition.cpp',
  'config.cpp',
  'congruence.cpp',
  'constrain.cpp',
  'contract.cpp',
  'cover.cpp',
  'decide.cpp',
  'decompose.cpp',
  'deduplicate.cpp',
  'definition.cpp',
  'drattracer.cpp',
  'elim.cpp',
  'elimfast.cpp',
  'ema.cpp',
  'extend.cpp',
  'external.cpp',
  'external_propagate.cpp',
  'factor.cpp',
  'file.cpp',
  'flags.cpp',
  'flip.cpp',
  'format.cpp',
  'frattracer.cpp',
  'gates.cpp',
  'idruptracer.cpp',
  'instantiate.cpp',
  'internal.cpp',
  'ipasir.cpp',
  'kitten.c',
  'lidruptracer.cpp',
  'limit.cpp',
  'logging.cpp',
  'lookahead.cpp',
  'lratchecker.cpp',
  'lrattracer.cpp',
  'lucky.cpp',
  'message.cpp',
  'minimize.cpp',
  'occs.cpp',
  'options.cpp',
  'parse.cpp',
  'phases.cpp',
  'probe.cpp',
  'profile.cpp',
  'proof.cpp',
  'propagate.cpp',
  'queue.cpp',
  'random.cpp',
  'reap.cpp',
  'reduce.cpp',
  'rephase.cpp',
  'report.cpp',
  'resources.cpp',
  'restart.cpp',
  'restore.cpp',
  'score.cpp',
  'shrink.cpp',
  'signal.cpp',
  'solution.cpp',
  'solver.cpp',
  'stable.cpp',
  'stats.cpp',
  'subsume.cpp',
  'sweep.cpp',
  'terminal.cpp',
  'ternary.cpp',
  'tier.cpp',
  'transred.cpp',
  'unstable.cpp',
  'util.cpp',
  'var.cpp',
  'veripbtracer.cpp',
  'version.cpp',
  'vivify.cpp',
  'walk.cpp',
  'walk_full_occs.cpp',
  'warmup.cpp',
  'watch.cpp',
]

dependencies = []
if host_machine.system() == 'windows'
  cc = meson.get_compiler('cpp')
  dependencies += [cc.find_library('psapi')]
endif

cpp_args = []
if not compiler.has_function('getc_unlocked', prefix: '#include <cstdio>')
  cpp_args += ['-DNUNLOCKED']
endif
if not compiler.has_function('closefrom', prefix: '#include <fcntl.h>')
  cpp_args += ['-DNCLOSEFROM']
endif
# wasi-libc provides signals, getrusage and getpid only as emulations, which
# have to be enabled and linked explicitly
if host_machine.system() == 'wasi'
  cpp_args += ['-D_WASI_EMULATED_SIGNAL',
               '-D_WASI_EMULATED_PROCESS_CLOCKS',
               '-D_WASI_EMULATED_GETPID']
  foreach lib : ['wasi-emulated-signal',
                 'wasi-emulated-process-clocks',
                 'wasi-emulated-getpid']
    dependencies += [compiler.find_library(lib)]
  endforeach
endif

cadical_lib = static_library('cadical',
                      sources: sources,
                      cpp_args: cpp_args,
                      pic: true)
cadical_dep = declare_dependency(
                  include_directories: include_directories('../include'),
                  link_with: cadical_lib,
                  dependencies: dependencies,
                  sources: header_targets)
