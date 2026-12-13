# KTLean pruning report — 13 December 2026

## Result and scope

This change applies the supplied **KTLean module audit.xlsx** to the tracked
`main` corpus at commit `f3775b030e7fa458f8cee7835b4cb6eb11a62c7c`.
It retires 68 flagged source modules, removes contaminated endpoints from four
mixed modules, and preserves the mathematical results identified for retention.
The resulting library has **120 source modules**, plus the `KTLean` root.

The work is prepared on `audit/prune-2026-12-13`. The original sources remain
recoverable from the base commit. The separate Riemann branch and the user's
untracked local Riemann files are outside this change.

The full default build passed with **3,472 jobs**. The post-build inventory
check found all **121 expected compiled modules** and no missing local imports.
The six octonion/Euler source files are byte-for-byte identical to the base.

## Audit provenance and decisions

- Workbook: `KTLean module audit.xlsx`.
- Workbook SHA-256: `0100c0e0535ec1c2d9d77decad42d0fbe38b52cf0321f2d8cd557e1ab80ed536`.
- Base commit: `f3775b030e7fa458f8cee7835b4cb6eb11a62c7c`.
- Original 181 audit records: [`SourceAudit.json`](SourceAudit.json).
- Applied disposition for every source: [`ModuleDisposition.csv`](ModuleDisposition.csv).

| Spreadsheet category | Modules | Applied treatment |
| --- | ---: | --- |
| Contaminated | 18 | Removed from the active source tree; original text retained in Git history. |
| Circular | 13 | Removed from the active source tree. |
| Vacuous or overnamed | 37 | Removed the flagged files; consolidated the small record API needed by retained examples. |
| Mixed: sound lemma, contaminated capstone | 4 | Kept sound mathematics; removed lookup endpoints and related wrappers. |
| Labelled conjecture | 1 | Retained as an explicit conjecture, with its inputs visible. |
| Sound: true by construction | 11 | Retained the defined models; narrowed provenance and scope claims where needed. |
| Sound: generic or trivial | 31 | Retained the recommended interfaces and elementary results; corrected misleading terminology. |
| Sound: real mathematics | 63 | Retained; removed obsolete dependencies or adapters where required. |
| Tooling | 3 | Retained and refreshed the executable axiom audit. |
| **Audited total** | **181** | **113 audited modules remain.** |

Six later verified octonion/Euler modules were added to those 113, and one
consolidated packet example replaces needed support from retired modules:
**113 + 6 + 1 = 120**.

The tracked Lean sources under `KTLean/` decreased from **66,706 to 33,889
lines**, a net reduction of **32,817 lines (49.2%)**. These are physical source
lines, including comments and blank lines. They measure the cleanup's size,
not mathematical progress.

## What was removed

The retirement list includes the typed glyph spectrum, its family and
attractor lookups, the concatenation called complete emergence, the alpha
lookup/projection chain, the circular Pascal and Yang–Baxter forcing chains,
the duplicate glyph-forcing carriers, the flagged OMBT wrappers, and physical
scale/token wrappers identified by the audit.

Every retired filename and the spreadsheet's reason are present in the
manifest. No retired module remains as an active import. Earlier source and
work-plan documents can be read at the base commit, for example:

```bash
git show f3775b0:KTLean/GlyphSpectrum.lean
```

This retains a precise record of the old construction without leaving it
inside the maintained build.

## Mathematics salvaged from mixed modules

| Module | Retained theorems | Retained content |
| --- | ---: | --- |
| `GlyphSpectralExponentialKernel` | 12 | The explicit rational recurrence, positivity, strict increase, and finite-step calculations. |
| `GlyphSpectralFibonacci` | 13 | The unique positive stable ratio, its quadratic equation, and reciprocal identities. |
| `GlyphSpectralWallisKernel` | 8 | Rational factor identities, finite-product recurrence, and positivity. |
| `GlyphSpectralWallisLimit` | 11 | Identification with the Wallis product, convergence, and reciprocal identities. |
| **Total** | **44** | **All retained theorem statements and proof bodies are unchanged.** |

Fifteen declarations were removed from these four modules: 13 theorems and
two definitions. These were typed-value registrations, conjunctions joining
sound lemmas to those registrations, or arbitrary orientation wrappers. The
underlying reciprocal identities remain.

The generic binary recurrence engine retains its 12 generic declarations;
14 glyph/forced-role wiring declarations were removed. A chosen closure
function is now presented as an input to that engine.

## Dependency repair and consolidation

`PacketExample.lean` supplies the small concrete record API needed by retained
state and projection examples: a block/address/payload record, pair swaps,
observation and escrow projections, and exact decomposition/reconstruction.
It has 30 declarations, including six theorems. Its header identifies it as
an example with chosen data.

Six retained modules were migrated to this API: `GlyphStateDynamics`,
`DirectedTkairos`, `DirectedTkairosWitness`, `Monad`, `RoutedResidueSensitive`,
and `TkairosLocality`. Their 100 theorem statements and 173 declarations are
preserved modulo the support-type and namespace relocation. The hidden-label
witness in `TkairosLocality` now directly uses two packets with the same visible
fields and different addresses.

`AdmissibleOperation` now imports `Flux` directly for its orientation type.
It and `GlyphState` explicitly import the product `Fintype` instance they need.
`PhysicalTokenInterface` uses the existing `KTMonad` cardinality and
`GlyphStateDynamics` coordinate involutions instead of the retired OMBT wrappers.

## Explicit conjectures and defined models

The gravity registration expression still has its supplied coefficients 14
and 180. Its analytic, positivity, monotonicity and logarithmic sensitivity
results remain. The `Holds` predicate now takes a dimensionless scalar directly;
its equivalence with the squared formula states the nonnegativity hypothesis.

All **27 numerical enclosure theorems** in `GravityRegistrationCertificate`
retain their original statements and proofs. Six adapters to retired physical
records or assumed alpha certificates were removed. These enclosures concern
the explicitly conjectured expression at supplied inputs.

The retained glyph and monad types are described as supplied finite
constructions. The group-action interfaces are described as conditional on
the supplied action. `Axioms` describes its predicates and realization
interfaces; `SpinorOrbit` describes its supplied involution and half-period.
These edits narrow the documentation to the mathematics actually encoded.

## API changes

This cleanup intentionally breaks imports of the 68 retired modules. Small
retained APIs were renamed to match their mathematical content:

| Old name | New name |
| --- | --- |
| `MonadInvariant.PhysicallyAdmissible` | `MonadInvariant.FrameInvariant` |
| `MonadInvariant.PhysicallyAdmissible.comp` | `MonadInvariant.FrameInvariant.comp` |
| `MonadOrbit.physicallyAdmissible_factors_through_orbit` | `MonadOrbit.invariantObservable_factors_through_orbit` |
| `MonadTrivialization.Trivialization.physicallyAdmissible_independent_of_transport` | `MonadTrivialization.Trivialization.invariantObservable_independent_of_transport` |
| `MonadProjection.ScalarProjection.physicallyAdmissible` | `MonadProjection.ScalarProjection.invariantObservable` |
| `GlyphSpectralExponentialFactorial.triadic_exponential_stream_is_factorial_series` | `GlyphSpectralExponentialFactorial.exponential_stream_is_factorial_series` |
| `GlyphSpectralExponentialLimit.triadic_exponential_stream_converges_to_e` | `GlyphSpectralExponentialLimit.exponential_stream_converges_to_e` |
| `PhysicalTokenInterface.monads_precede_physical_tokenization` | `PhysicalTokenInterface.source_state_cardinality` |
| `PhysicalTokenInterface.monad_dynamics_precede_physical_tokenization` | `PhysicalTokenInterface.source_state_coordinate_flips_involutive` |
| `PhysicalTokenInterface.physical_token_interface_emerges` | `PhysicalTokenInterface.token_record_and_signature_properties` |

The Monad family names above are within `KTLean`; `PhysicalTokenInterface`
is a root namespace. Mathematical statements and proofs are preserved modulo
the listed names and replacement of retired definitional wrappers.

## Build and verification

The previous default target selected the hello-world executable. The revised
configuration sets `defaultTargets = ["KTLean"]` and the recursive library
`globs = ["KTLean.*"]`. The example executable is removed. CI runs source
inventory/import validation, the default library build, and compiled coverage
validation.

Verification performed on the final Lean sources:

| Check | Result |
| --- | --- |
| Pinned compiler | Lean 4.31.0, commit `68218e876d2a38b1985b8590fff244a83c321783`. |
| Dependency pins | `lean-toolchain` and `lake-manifest.json` unchanged. |
| Default `lake build` | Passed; 3,472 jobs, zero compiler errors. |
| Source inventory | 120 retained source modules; all 68 retired modules absent. |
| Local imports | All 148 local imports resolve within the retained corpus. |
| Compiled coverage | All 121 expected `.olean` files present, including the root module. |
| Frozen additions | All six octonion/Euler files match the base byte-for-byte. |
| Source scan, excluding comments and strings | No `sorry`, `sorryAx`, or `axiom` declaration tokens. Sixteen existing `native_decide` uses remain. |
| Selected logical dependency audit | Regenerated by `lake env lean KTLean/AxiomAudit.lean`; see the captured output and manifest. |
| Diff formatting | `git diff --check` passed. |

The single build warning is a pre-existing unused section variable in
`SevenForcingOrbitFiber`; that source is unchanged and the warning is not
suppressed. Machine-readable evidence is in [`BuildVerification.json`](BuildVerification.json).

The axiom audit covers 45 selected theorems, including all 31 in the six
unchanged octonion/Euler modules. Those 31 use only subsets of `propext`,
`Classical.choice`, and `Quot.sound`. The retained Fano automorphism count has
an explicit `native_decide` dependency; the whole library is not claimed to
be free of native evaluation.

The inventory checker validates coverage after a successful build; it does
not replace Lean's proof checking or assess a theorem's relevance. The scope
of the retained families is recorded in `CriticalTheoremAudit.md`.

## Documentation and adoption

The README, selected definition ledger, verification manifest, axiom output,
and critical-theorem audit now describe the retained corpus. Three obsolete
planning/audit-output documents are retired to Git history. Historical
notebook entries remain under a notice identifying them as earlier project
states.

Use a clean worktree when reviewing this branch. The previously reported
untracked Riemann files belong to the original checkout; they should remain
there. The recursive build and inventory checker intentionally detect any
extra Lean files placed under `KTLean/` in the review tree.
