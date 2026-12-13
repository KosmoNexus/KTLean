# Scope of retained theorem families

This record replaces the pre-audit structural-spine report. The executable
dependency queries are in `KTLean/AxiomAudit.lean`; current results are captured
in `AxiomAuditOutput.txt` and `VerificationManifest.csv`.

| Family | Formal content | Inputs and scope |
| --- | --- | --- |
| `SevenForcingCapstone` | Lower bound and least nondegenerate cardinality for the encoded finite Steiner triple systems. | Nondegeneracy, finiteness and the stated minimality assumptions matter. A general triple system is not proved to have exactly seven points. |
| `FanoAutomorphismCardinality` | The automorphism group of the specified seven-point incidence table has 168 elements. | This is a finite incidence result. Some finite verifications use `native_decide`. |
| `HurwitzBoundary` | The quaternion carrier has dimension four and its constructed double has dimension eight. | The dimension calculation is not a classification of all possible algebras or a derivation of a physical dimension. |
| `OctonionUnits`, `OctonionUnitTriples`, `OctonionFanoBridge`, `OctonionOrientation` | Unit products for the explicit Cayley–Dickson multiplication, a Steiner completion on imaginary unit indices, its Fano correspondence, and multiplication signs. | The multiplication convention is supplied in the construction; the correspondence and sign identities are proved. |
| `OctonionComplexPlanes`, `OctonionEuler` | Multiplication in each specified complex plane, injectivity, the one-parameter turn law, and Euler/half-turn/quarter-turn/full-turn identities. | These transport classical complex identities into a constructed carrier. They do not derive the carrier or its dimension from Euler's identity. |
| `GlyphSpectralFibonacci` | Algebra of a chosen second-order recurrence and its unique positive stable ratio. | The recurrence is an input. Typed glyph registrations and the contaminated closure capstone were removed. |
| `GlyphSpectralExponential*` | A chosen recurrence equals reciprocal-factorial increments and partial sums; the sums converge to `Real.exp 1`. | Classical identification and convergence of the specified recurrence, without a derived glyph selection law. |
| `GlyphSpectralWallis*` | Product/defect identities and convergence of the specified Wallis stream to `Real.pi / 2`. | The product is supplied. Typed circle registrations and the claimed forcing endpoint were removed. |
| `GravityRegistrationConjecture`, `GravityRegistrationCertificate` | Algebraic properties and numerical enclosures of the conjectured formula. | Coefficients 14 and 180 and numerical input windows are explicit inputs. The certificate does not prove the physical conjecture. |
| `Glyph`, `GlyphState`, `Monad` | Cardinalities and coordinate operations for the encoded finite carriers. | Seven Fano points, three roles and two orientations are supplied; four state tags are supplied. Counts 42 and 168 describe those constructions. |
| `PacketExample` and projection modules | Record decomposition/reconstruction, pair swaps, observable fibers and selected hidden-label examples. | These are chosen examples and generic projection facts, not a derivation of Yang–Baxter dynamics or physical tokenization. |
| `MonadInvariant`, `MonadOrbit`, `MonadProjection`, `MonadTrivialization` | Invariant observables descend through orbits and are independent of supplied transport choices under their hypotheses. | The group action and the invariance hypotheses are inputs. The retained terminology is `FrameInvariant`. |

## Removed conclusions

The active library no longer imports the typed glyph spectrum, its constant
lookups, the claimed alpha derivation, the circular Pascal/Yang–Baxter forcing
chains, or the wrappers identified for retirement in the audit. The exact
module list and original reasons are in `audit/ModuleDisposition.csv` and
`audit/SourceAudit.json`.

The maintained `main` corpus contains no theorem proving the Riemann
hypothesis. The separate Riemann branch was outside this pruning operation.

## Review standard

A theorem's role is determined by its full statement, including its input
definitions and hypotheses. The dependency output checks logical premises;
the table above records why a compiled theorem supports its stated scope.
Future stronger claims require a theorem connecting those inputs to the
intended structure.
