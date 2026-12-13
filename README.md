# KTLean

KTLean is a Lean 4 mathematics library developed in the Kosmoplex Theory
project. The maintained corpus contains finite incidence mathematics,
Cayley–Dickson and quaternion constructions, octonion unit calculations,
Euler identities in octonion complex planes, classical recurrence limits,
and explicitly defined state and projection models.

The December 2026 audit removed unsupported derivation claims and redundant
wrappers from the active library. The current source inventory is **120
modules**, plus the `KTLean` root module. The full inventory and the reason
for each retirement are recorded in [ModuleDisposition.csv](audit/ModuleDisposition.csv).
See [PruningReport.md](audit/PruningReport.md) for the changes and verification
evidence.

Project website: [thektproject.org](https://thektproject.org).

## What is retained

| Area | What the formalization establishes |
| --- | --- |
| Steiner and Fano incidence | Counting constraints on finite Steiner triple systems; the least nondegenerate cardinality is seven; identification of a seven-point system with the explicit Fano system under the stated hypotheses. |
| Fano symmetry | Frames, automorphisms, their correspondence, and the automorphism count; difference-set and character-sum results. |
| Quaternion and Cayley–Dickson algebra | Explicit multiplication, composition constructions, and dimensions of the constructed carriers. |
| Octonion units and Euler identities | The unit multiplication table, its Fano incidence and orientation, complex-plane multiplication inside the constructed octonion carrier, and transport of the complex Euler identity into those planes. |
| Classical recurrences | Fibonacci fixed-point algebra, reciprocal-factorial partial sums converging to `exp 1`, and the Wallis product converging to `pi / 2`. |
| Defined models and interfaces | A chosen glyph carrier, finite state tags, reversible iteration, projections and fibers, and invariant observables under a supplied group action. Their cardinalities and laws are relative to their explicit definitions and hypotheses. |
| Conjectured gravity formula | Algebraic properties and numerical enclosures for a formula with supplied coefficients and input intervals. The formula remains explicitly conjectural. |

The six octonion/Euler source files are unchanged from commit
[`f3775b0`](https://github.com/KosmoNexus/KTLean/commit/f3775b030e7fa458f8cee7835b4cb6eb11a62c7c).
The old typed glyph spectrum and its claimed derivations of physical
constants have been retired. There is no RH proof or derivation of measured
physical constants in this maintained corpus.

## Build the complete retained library

Install Git and Lean through `elan`, then run:

```bash
git clone https://github.com/KosmoNexus/KTLean.git
cd KTLean
lake build
python3 scripts/check_retained_corpus.py --require-built
```

`lean-toolchain` and `lake-manifest.json` pin the compiler and dependencies.
The first build may need Mathlib's cache. `lakefile.toml` makes `KTLean` the
default target and uses the recursive `KTLean.*` glob, so the default build
compiles every retained source module, including modules not imported by
`KTLean.lean`. Modules are compiled in their own import environments rather
than forced into one umbrella import.

The Python check compares source files with the disposition manifest,
rejects imports of retired modules, and, with `--require-built`, checks that
each retained module has a build artifact. CI runs this check before and
after the default build.

For a particular module:

```bash
lake build KTLean.OctonionEuler
```

## Logical dependency audit

```bash
lake env lean KTLean/AxiomAudit.lean
```

[AxiomAudit.lean](KTLean/AxiomAudit.lean) prints dependencies of selected
theorems, including every theorem in the six octonion/Euler files. The
captured output is [AxiomAuditOutput.txt](AxiomAuditOutput.txt), with a
machine-readable index in [VerificationManifest.csv](VerificationManifest.csv).
Some retained finite proofs use `native_decide`; any such dependencies in
the selected audit are recorded explicitly.

Compilation checks the stated propositions and their hypotheses. Definition
provenance and the scope of each mathematical claim are recorded separately
in [CriticalTheoremAudit.md](CriticalTheoremAudit.md) and
[DefinitionLedger.csv](DefinitionLedger.csv).

## Starting points

- [OctonionEuler.lean](KTLean/OctonionEuler.lean) and [OctonionFanoBridge.lean](KTLean/OctonionFanoBridge.lean).
- [SevenForcingCapstone.lean](KTLean/SevenForcingCapstone.lean), with its explicit minimality hypotheses.
- [FanoAutomorphismCardinality.lean](KTLean/FanoAutomorphismCardinality.lean).
- [GlyphSpectralExponentialLimit.lean](KTLean/GlyphSpectralExponentialLimit.lean) and [GlyphSpectralWallisLimit.lean](KTLean/GlyphSpectralWallisLimit.lean).
- [PacketExample.lean](KTLean/PacketExample.lean), a consolidated record/swap example used by retained projection modules.
- [GravityRegistrationConjecture.lean](KTLean/GravityRegistrationConjecture.lean), whose status and inputs are explicit.

## Earlier material

Retired source files and earlier work plans remain available in Git history
at the audit's base commit
[`f3775b030e7fa458f8cee7835b4cb6eb11a62c7c`](https://github.com/KosmoNexus/KTLean/tree/f3775b030e7fa458f8cee7835b4cb6eb11a62c7c).
For example, `git show f3775b0:KTLean/GlyphSpectrum.lean` retrieves the old
typed spectrum without returning it to the build.

The [Draft 1 Zenodo release](https://doi.org/10.5281/zenodo.21610428) and older
entries in [CHANGELOG.md](CHANGELOG.md) document the pre-audit project. Their
claims and module lists are historical; use the current audit files for the
maintained corpus.

## Collaboration and license

Independent review, corrections, and alternate formalizations are welcome.
Contributions should state their hypotheses, distinguish input definitions
from derived results, and compile as part of the complete default build.

KTLean is released under the [MIT License](LICENSE).
