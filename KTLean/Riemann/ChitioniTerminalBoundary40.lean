import KTLean.Riemann.ChitioniCanonicalTransitionAudit39
import KTLean.GlyphSpectralSpinorialBoundary
import KTLean.GlyphSpectralAlphaBoundary
import KTLean.GlyphSpectralBoundaryCombinatorics
import KTLean.Riemann.ChitioniOMBTJunction38

/-!
# Riemann Module 40 — The 147/137 Terminal Boundary and OMBT

Formal status: CANONICAL FINITE BOUNDARY AUDIT + OMBT COMPATIBILITY.
This module introduces no new gap gate, transition, or spectral operator.

The canonical terminal Frobenius stride is `.four`, with two sheets:
  `.forward` -> 147: sevenfold geometric closure depth, 7 * C(7,2)
  `.reverse` -> 137: reversible projection channel count,
                     2 * C(8,4) - 3.

Both numbers have preexisting constructions and are registered at glyph
positions 41 and 42. The two preceding pairs (21,42) and (23,46) are
oriented doubles; the terminal pair is NOT.

The structural Chitioni hypothesis is that a geometric closure on one
sheet can be followed by a projection boundary on the other sheet, while
a recursively updated OMBT escrow retains the historical distinction.

This module checks what can already be proved without importing that
hypothesis as an axiom or defining a desired transition:

(1) distinct terminal values and exact glyph registration;
(2) the failure of terminal oriented doubling;
(3) the terminal sheet flip and local two-step return;
(4) the concrete routed OMBT remains two-step periodic despite (1)-(3);
(5) a *conditional* escrow-change criterion for any future extension.

The numbers 147 and 137 are COUNTS in current Lean definitions, not
functions from routed source states to projected states. No operator
realizing G41/G42 as actual OMBT transformations is yet constructed.
-/

namespace KTLean.Riemann.ChitioniTerminalBoundary40

open GlyphSpectralSpinorialBoundary
open GlyphForcingOrientation

/-- The geometric closure boundary is the terminal forward value. -/
theorem geometric_boundary_is_147 :
    spinorialBoundaryValue .four .forward = 147 := by
  exact spinorialBoundaryValue_four_forward

/-- The projection-channel boundary is the terminal reverse value. -/
theorem projection_boundary_is_137 :
    spinorialBoundaryValue .four .reverse = 137 := by
  exact spinorialBoundaryValue_four_reverse

/-- Recover the two counts from their preexisting, distinct sources. -/
theorem terminal_sources_are_combinatorial :
    GlyphSpectralBoundaryCombinatorics.sevenfoldClosureDepth =
      7 * 21 ∧
    GlyphSpectralAlphaBoundary.usableProjectionChannels =
      2 * Nat.choose 8 4 - 3 := by
  constructor
  · calc
      GlyphSpectralBoundaryCombinatorics.sevenfoldClosureDepth = 147 :=
        GlyphSpectralBoundaryCombinatorics.sevenfoldClosureDepth_eq_oneFortySeven
      _ = 7 * 21 := by decide
  · calc
      GlyphSpectralAlphaBoundary.usableProjectionChannels = 137 :=
        GlyphSpectralAlphaBoundary.usableProjectionChannels_eq_oneThirtySeven
      _ = 2 * Nat.choose 8 4 - 3 := by decide

/-- Both terminal values occupy their actual canonical glyph slots.
    The List indices are zero-based: 40 = G41, 41 = G42. -/
theorem terminal_glyph_positions :
    GlyphSpectrum.values[40]? = some (.natural 147) ∧
    GlyphSpectrum.values[41]? = some (.natural 137) := by
  exact ⟨
    GlyphSpectralBoundaryCombinatorics.derived_boundary_positions.2.2,
    GlyphSpectralAlphaBoundary.alphaBoundary_registered_at_glyph_fortyTwo
  ⟩

/-- The terminal sheets are distinct; this is the established
    numerical bifurcation, NOT a proven inter-sheet physical map. -/
theorem terminal_values_distinct :
    spinorialBoundaryValue .four .forward ≠
      spinorialBoundaryValue .four .reverse := by
  exact terminal_boundary_bifurcation.2.2

/-- Unlike the two preceding boundary pairs, the terminal values
    are not related by the oriented doubling law. -/
theorem terminal_is_not_oriented_double :
    spinorialBoundaryValue .four .reverse ≠
      2 * spinorialBoundaryValue .four .forward := by
  rw [projection_boundary_is_137, geometric_boundary_is_147]
  norm_num

/-- The terminal boundary value changes under one actual sheet flip. -/
theorem terminal_value_changes_under_sheet_flip
    (sheet : ForcedOrientation) :
    spinorialBoundaryValue .four (boundarySheetFlip sheet) ≠
      spinorialBoundaryValue .four sheet := by
  cases sheet with
  | forward =>
      change (137 : Nat) ≠ 147
      decide
  | reverse =>
      change (147 : Nat) ≠ 137
      decide

/-- The *same* canonical terminal value is recovered after two flips. -/
theorem terminal_value_returns_after_two_flips
    (sheet : ForcedOrientation) :
    spinorialBoundaryValue .four
        (boundarySheetFlip (boundarySheetFlip sheet)) =
      spinorialBoundaryValue .four sheet := by
  cases sheet <;> rfl

/-- Critical negative control. The distinct terminal glyph values
    coexist with a PERIODIC concrete OMBT state transition: the
    numerical bifurcation alone cannot be a nonreturn theorem. -/
theorem terminal_bifurcation_coexists_with_periodic_ombt :
    spinorialBoundaryValue .four .forward ≠
        spinorialBoundaryValue .four .reverse ∧
    (∀ source : MemoryEscrowRouted.CompleteState,
      MemoryEscrowRouted.completeStep
        (MemoryEscrowRouted.completeStep source) = source) := by
  exact ⟨
    terminal_values_distinct,
    MemoryEscrowRouted.completeStep_involutive
  ⟩

/-- Given an independently established full-state nonreturn and
    visible return, the OMBT interface forces an escrow change.
    This imports the criterion from Module 38; it DOES NOT prove
    either return or nonreturn for a new physical transition. -/
theorem any_terminal_cycle_nonreturn_requires_escrow
    (I : OMBTProjectionInterface.Interface)
    (step : I.SourceState → I.SourceState)
    (source : I.SourceState)
    (hVisible :
      I.visible (step (step source)) = I.visible source)
    (hNonreturn :
      step (step source) ≠ source) :
    I.escrow (step (step source)) ≠ I.escrow source := by
  exact
    ChitioniOMBTJunction38.escrow_change_of_two_step_visible_return
      I step source hVisible hNonreturn

/-!
## Module 40 verdict

FORMALIZED (subject to compilation in the project Lean environment):
* G41 = 147 = 7 * 21, the terminal geometric closure count.
* G42 = 137 = 2 * C(8,4) - 3, the terminal projection count.
* Their values are distinct, unlike an oriented doubling.
* Flipping the sheet swaps which terminal value is selected; two
  flips restore the original boundary evaluation.
* Those facts do not change the existing OMBT's two-step periodicity.
* Any genuine future transition with visible return and complete
  nonreturn must change escrow (a Module 38 theorem).

UNPROVED:
* That G41 and G42 are operators on concrete OMBT states, rather
  than merely distinct registered numerical boundary evaluations.
* That either glyph selects a gap-mediated cross-level operation.
* That such an operation is canonical, forced, nonperiodic, or
  related to a zeta/xi analytic continuation.

NEXT TEST:
Construct the actual source-state action corresponding to each
terminal glyph from existing projection/routing constraints.
Check its type, admissibility, composition, and memory update before
claiming a Chitioni junction. If no such action is forced, report
the missing operational definition explicitly.
-/

end KTLean.Riemann.ChitioniTerminalBoundary40

#print axioms KTLean.Riemann.ChitioniTerminalBoundary40.geometric_boundary_is_147
#print axioms KTLean.Riemann.ChitioniTerminalBoundary40.projection_boundary_is_137
#print axioms KTLean.Riemann.ChitioniTerminalBoundary40.terminal_sources_are_combinatorial
#print axioms KTLean.Riemann.ChitioniTerminalBoundary40.terminal_glyph_positions
#print axioms KTLean.Riemann.ChitioniTerminalBoundary40.terminal_values_distinct
#print axioms KTLean.Riemann.ChitioniTerminalBoundary40.terminal_is_not_oriented_double
#print axioms KTLean.Riemann.ChitioniTerminalBoundary40.terminal_value_changes_under_sheet_flip
#print axioms KTLean.Riemann.ChitioniTerminalBoundary40.terminal_value_returns_after_two_flips
#print axioms KTLean.Riemann.ChitioniTerminalBoundary40.terminal_bifurcation_coexists_with_periodic_ombt
#print axioms KTLean.Riemann.ChitioniTerminalBoundary40.any_terminal_cycle_nonreturn_requires_escrow
