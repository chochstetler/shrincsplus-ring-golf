# Ordered-event drafts: build report (2026-12-19)

Kernel check of the ordered-event modules whose header says `DRAFT, UNTESTED (not built)` (or
`checked standalone` / `stub-checked`, i.e. not built in this repository), claimed in
[issue #3](https://github.com/bramcohen/shrincsplus-ring-golf/issues/3). Branch
`chochstetler/work` at `75d8751` (upstream `main` up to `39706bd` plus `LeafDate`). Before the run
`origin/main` was fetched again (up to `f749870`). Since `39706bd` it only adds new modules. None
of the modules below changed upstream, and none was promoted there.

## Summary

- **The cover route cannot be built from this repository.** `EventCoverChain`, `EventSetRecR`,
  `EventCoverDedupe`, `EventCoverRoots`, `EventCoverDays`, `EventCoverStep` and `EventClosure3`
  each have an import closure of about 2,700 modules, and that closure reaches **47 excluded
  generated tables** (`tables/EXCLUDED.csv`, 2.0 MB in all). `build.py` stops before it compiles
  anything. Only one of the 47 (`LatestWide`, `rootextensions/generate.py`) names its generator.
  The way in is the HighSource base layer:
  `EventCoverChain -> OrderedCoverPrice -> OrderedCoverSplit -> EventKernel -> HighSourceConditional
  -> HighSourcePrefix -> HighSourceContacts -> HighSourceInitial -> HighSourceAxes -> HighSourceFirst
  -> HighSourceTop -> Alias29Alphabet` (a table). `EventCoverStep` gets there through
  `WitnessUnion -> BlockCover -> DayCover -> EventBox -> HighSourceInitial`, and `EventClosure3`
  through `WideZero -> CensusRate -> MarkerWide -> ChainOrderedProof* -> ChainLateProof ->
  Uniform2754ChainLateProofTicks` (a table). The same holds for `OrdFreeDefs/Roots/Chain/Pairs/Tree`
  and `OrdAntiGeom/OrdAntiRuns` (through `OrdAvail -> OrdGeom -> OrdEarly2 -> OrdEarly ->
  SpecialTab -> ... -> EventCoverChain`) and for `LeafDate` (through `EventKernel`, 24 tables).
  Of the 222 `src/Uniform2754HighSourceOrderedEvent*.lean` files marked `DRAFT, UNTESTED`, only
  7 have a table-free closure. They are all in the table below.
- **Every table-free draft builds, with no source change.** That is 13 modules on the branch
  (the 7 above, the `checked standalone`/`stub-checked` modules `OrdBranch/2/3` and
  `OrdRunGas/2`, and `OrdPathGas`, an unmarked dependency of `OrdRunSum`). Upstream's new
  `OrdRunGasKap` was also checked out-of-tree against them. No module needed a fix.
- **Axioms.** Every declaration of every built module, not only the main theorems, depends on
  exactly `propext`, `Classical.choice` and `Quot.sound`, or on a subset of them. No `sorryAx`,
  no `Lean.ofReduceBool` (`native_decide`) and no other axiom appears. No compile produced a
  `declaration uses 'sorry'` warning.

## Results

Times are wall seconds of the one `lean` process for the module, with `-j 4`
(`UNIFORM_LEAN_THREADS=4`). CPU is that process's user+kernel time. Peak WS is the OS peak
working set of the process, and peak commit is its peak private bytes
(`PeakPagefileUsage`). 1 MiB = 2^20 bytes. "Thm/decl" counts the theorems and all declarations
of the module that the axiom audit covered.

| Module (`Uniform2754HighSourceOrderedEvent…`) | Status | Wall s | CPU s | Peak WS MiB | Peak commit MiB | Thm / decl | Axioms (all decls) | Main theorems (`#print axioms`) | Header before |
|---|---|---:|---:|---:|---:|---|---|---|---|
| `OrdEnvMono` | pass | 77.0 | 69.8 | 3433 | 8002 | 5 / 5 | propext, choice, Quot.sound | `env_prod_mono`, `env_pair_mono`, `env_link_mono`, `env_sum_mono`, `env_max_mono` | UNTESTED |
| `OrdBirthGeom` | pass | 76.9 | 72.9 | 3441 | 7975 | 5 / 5 | same | `birth_total`, `birth_total_five` | UNTESTED |
| `OrdRootExcessLean` | pass (4 linter warnings: unused `ring`, l. 29, 33) | 71.9 | 69.9 | 3446 | 7975 | 9 / 15 | same | `rootKappa_le_geom`, `rootKappa_le_of_le`, `rootKappa_le_small` | UNTESTED |
| `OrdBranch` | pass | 98.9 | 79.2 | 3456 | 7982 | 12 / 50 | same | `Zbr_empty_le` | checked standalone |
| `OrdBranch2` | pass | 115.7 | 96.5 | 3453 | 7977 | 6 / 19 | same | `Zbr_le_pair` | stub-checked |
| `OrdBranch3` | pass | 112.2 | 79.0 | 3453 | 7979 | 4 / 15 | same | `Zcum_le` | stub-checked |
| `OrdRunGas` | pass | 49.5 | 37.1 | 992 | 2175 | 5 / 19 | same | `Zrun_le` | checked standalone |
| `OrdRunGas2` | pass | 25.8 | 24.3 | 990 | 2173 | 8 / 29 | same | `Z3_le` | checked standalone |
| `OrdInsert` | pass | 53.4 | 44.8 | 1820 | 3985 | 5 / 7 | same | `insert_ordered`, `insert_bound`, `insert_ordered_le` | UNTESTED |
| `OrdPathGas` (dependency of `OrdRunSum`) | pass | 81.1 | 81.1 | 3478 | 8029 | 12 / 59 | same | `gas_eq_sum`, `Z_le_pow`, `Zrun_le_Z`, `Zrun_le_pow` | (no marker) |
| `OrdRunSum` | pass | 70.5 | 65.1 | 3453 | 7985 | 17 / 45 | same | `runFrom_eq_rsum`, `Zrun_eq_sum`, `Zsum_le_pow` | UNTESTED |
| `OrdCycGas` | pass (3 unused-simp-arg linter warnings, l. 134, 196) | 42.7 | 44.0 | 3448 | 8012 | 14 / 29 | same | `okR_iff`, `adj_eq_sum`, `Zcyc_cut`, `Zcyc_le_pow` | UNTESTED |
| `OrdCycRot` | pass | 44.7 | 45.5 | 3443 | 7975 | 11 / 22 | same | `cycOK_iff`, `Zcyc_rot`, `Zcyc_le_pow_of_zero` | UNTESTED |
| `OrdRunGasKap` (upstream `4ae5df0`, not on this branch; checked out-of-tree) | pass | 26.6 | 38.0 | 1077 | 2278 | 45 / 93 | same | `kap_step`, `Zrun_le_kap`, `Z3_le_kap` | (checked) |

The cost is dominated by loading imports. Baselines, measured the same way, for a file that
contains only the imports:

| Imports only | Wall s | CPU s | Peak WS MiB | Peak commit MiB |
|---|---:|---:|---:|---:|
| `import Mathlib` (`OrdEnvMono`, `OrdBirthGeom`, `OrdRootExcessLean`, `OrdBranch*`, `OrdPathGas`) | 30.6 | 30.3 | 3196 | 7942 |
| `import Mathlib.Tactic` (`OrdInsert`) | 19.0 | 18.6 | 1710 | 3969 |
| `OrdRunGas`'s five Mathlib imports | 9.1 | 9.0 | 932 | 2161 |

So the proofs themselves add at most about 280 MiB of working set over their imports (`OrdPathGas`),
and about 15–66 s of CPU.

### Not built (closure reaches excluded tables)

| Module | Closure (modules) | Excluded tables reached |
|---|---:|---:|
| `EventCoverStep` | 2,699 | 47 |
| `EventCoverDays` | 2,700 | 47 |
| `EventCoverRoots` | 2,701 | 47 |
| `EventCoverDedupe` | 2,702 | 47 |
| `EventCoverChain` | 2,704 | 47 |
| `EventSetRecR` | 2,706 | 47 |
| `EventClosure3` | 2,699 | 47 |
| `OrdAntiGeom`, `OrdAntiRuns` | 2,741, 2,742 | 47 |
| `OrdFreeDefs`, `…Roots`, `…Chain`, `…Pairs`, `…Tree` | 2,743 – 2,747 | 47 |
| `LeafDate` (no DRAFT marker) | 1,040 | 24 |

In all, 215 of the 222 `DRAFT, UNTESTED` ordered-event modules are blocked this way (the rows
above, and `Special*`, `OrdCap*`, `OrdGas*`, the `Ck*`/`Geo*`/`Norm*` family, …). The 47 tables are: `Alias29Alphabet`,
`Alias29CachedRows`, `Alias29ContactsPairQuotes`, `Alias29ContactsReplay`, `Alias29CostLiteral`,
`Alias29GuardNumbers`, `Alias29HeaderTickets`, `Alias29PinWeightData`, `Alias29Pooled`,
`Alias29WaveGaps`, `Alias29Weights`, `DirectTable`, `ExitData`, `Joint`, `LatestWide`, `Ledger`,
`MorePairs`, `PairBatch0`–`PairBatch4`, `PairNumbers`, `PriceBounds`, `RootGuardCertEval`,
`Second`, `Shares`, `TightCoverage`, `Uniform2754ChainLateProofTicks`,
`Uniform2754ChainRepairCatalogue`, `Uniform2754ChainRepairGapClipPlan`,
`Uniform2754ChainRepairGapTrimPlan`, `Uniform2754ChainRepairLayoutBins`,
`Uniform2754HighSourceCoefficient`, `Uniform2754HighSourceJointTable`,
`Uniform2754HighSourceOrbitFirstLoad29/30/41/52/63`, `Uniform2754HighSourceOrbitPrices`,
`Uniform2754HighSourceRollingArchive`, `Uniform2754HighSourceRollingSparseBook`,
`Uniform2754HighSourceTable`, `Uniform2754OrdinaryGapLimits`, `Uniform2754OrdinaryHistoryFees`,
`Uniform2754OrdinaryPrices`.

## Environment

- Windows 11 Pro (build 26300), Intel Core Ultra 5 125H (18 logical CPUs), 31.5 GB RAM.
- Lean `v4.33.1` through elan, Mathlib `v4.33.1` from `lake exe cache get`, and the
  `lake-manifest.json` pins. Python 3.14.
- Load: another agent was compiling on the same machine during the run, and the first modules ran
  while the Lake build of the VCVio/riscv-zkvm targets was finishing. Wall times are single runs
  and carry that noise (`OrdEnvMono` took 77 s against a 31 s `import Mathlib` baseline measured
  later on a quieter machine). CPU time and peak memory are the more stable figures.
- **Environment repair (no repository change):** the Mathlib cache lacked the oleans of
  `Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.RingInverseOrder` and
  `…Rpow.IntegralRepresentation`. Their `.olean.server` paths under the checkout pass Windows'
  260-character limit, so the cache unpack (and `lake build`) cannot write them, and
  `import Mathlib` fails. They were compiled with Mathlib's own options
  (`lean -DautoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -R .lake/packages/mathlib`)
  to `-o` paths written through a short directory junction to the checkout. On a machine with a
  short checkout path, nothing needs to be done.

## Method

- **Build:** `lake env python tools/build.py <Module>` with `UNIFORM_LEAN_THREADS=4`, one module
  (closure) at a time. That is the repository's own route: `lean -j 4 -R src -o .build/<M>.olean
  src/<M>.lean`, with default options.
- **Time and memory:** a wrapper (not committed) ran `tools/build.py` unchanged. It replaced only
  the `subprocess.run` call for each `lean -o` compile with `Popen` of the same argument list.
  Under `lake env`, `lean` resolves to the real toolchain `lean.exe`, not the elan proxy, so the
  process handle is the compiler itself. With `-j` Lean uses threads, not child processes. A
  thread read `GetProcessMemoryInfo(handle)` every 100 ms, and once more after exit while the
  handle was still open, and kept `PeakWorkingSetSize` (the OS-maintained peak, equivalent to
  .NET `PeakWorkingSet64`) and `PeakPagefileUsage`. Because the OS counter is a running maximum,
  polling cannot miss a short spike. Wall time is from `Popen` to exit. CPU time comes from
  `GetProcessTimes` after exit.
- **Axioms:** for each module, a scratch file `import <M>` ran a `run_cmd` that walks
  `env.const2ModIdx`, takes every constant defined in `<M>`, and calls `Lean.collectAxioms` on it
  (the function behind `#print axioms`). It printed the per-theorem lists, their union and any
  declaration outside {propext, Classical.choice, Quot.sound}. The modules' own `#print axioms`
  lines (listed as main theorems above) were also checked in the compile output. Every union is
  `[Quot.sound, Classical.choice, propext]`, and no declaration was flagged.
- **Reachability:** a breadth-first walk of `tools/build.py`'s `header_imports` over `src/`
  against `tables/EXCLUDED.csv`, which agrees with `build.py --missing-tables`.

## Fixes

None. Every table-free module compiled as written, so no statement and no proof was changed.

## Remaining

- The cover route (`EventCoverChain` … `EventClosure3`) and every ordered-event draft above the
  HighSource base layer stay unchecked here until the 47 tables are back in `src/`
  (regenerated, or replaced by Lean definitions). Even with the tables, that closure is about
  2,700 modules.
- The headers of the 13 modules were left as they are (still `DRAFT, UNTESTED` or
  `checked standalone`/`stub-checked`). Promoting them is the maintainers' call.
