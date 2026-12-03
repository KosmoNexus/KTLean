import KTLean.Riemann.ChitioniRecursiveClosure35

/-!
# Chitioni Test 36 — Gap Gating Versus Intrinsic Necessity

Formal status: controlled counterfactual experiment, NOT a proof that
KT's heptaflake gap is structurally necessary for every nonabsorbing
recurrence.

This module reuses the real Pascal-mod-3 control field and the exact
complete-state transition from Module 35. Only the gate is varied.
We distinguish the TRUE claim (a gap is necessary inside this *chosen*
gated transition model) from the stronger claim (KT forces all
admissible transitions to be gap-gated), which remains unproved.
-/

namespace KTLean.Riemann.ChitioniGapNecessity36

open KTLean.Riemann.ChitioniRecursiveClosure35
open GlyphForcingOrientation

/-- Gate predicate from the existing Pascal control field. -/
def isGap (n k : Nat) : Bool :=
  decide (PascalMod3.control n k = PascalMod3.Control.inactive)

/-- The actual row-three inactive position opens the gate. -/
theorem gap_enabled : isGap 3 1 = true := by
  decide

/-- The actual row-three active position leaves the gate shut. -/
theorem filled_disabled : isGap 3 0 = false := by
  decide

/-- A proposed admissibility rule: extend only at a Pascal gap. -/
def stepAt (k : Nat) (s : CompleteState) : CompleteState :=
  if isGap 3 k then extend s else s

/-- The gap and filled positions use EXACTLY the same transition. -/
theorem stepAt_gap (s : CompleteState) :
    stepAt 1 s = extend s := by
  simp [stepAt, gap_enabled]

theorem stepAt_filled (s : CompleteState) :
    stepAt 0 s = s := by
  simp [stepAt, filled_disabled]

/-- A controlled orbit beginning at depth zero on the forward sheet. -/
def runAt (k : Nat) : Nat → CompleteState
  | 0 => (0, .forward)
  | n + 1 => stepAt k (runAt k n)

/-- With an enabled gap, the controlled orbit is Module 35's orbit. -/
theorem runAt_gap (n : Nat) :
    runAt 1 n = ChitioniRecursiveClosure35.orbit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [runAt, stepAt_gap, ChitioniRecursiveClosure35.orbit, ih]

/-- A closed gate makes the controlled orbit stationary. -/
theorem runAt_const_of_disabled (k : Nat)
    (h : isGap 3 k = false) (n : Nat) :
    runAt k n = (0, .forward) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [runAt, stepAt, h, ih]

/-- The specific filled position is stationary at every depth. -/
theorem runAt_filled (n : Nat) :
    runAt 0 n = (0, .forward) := by
  exact runAt_const_of_disabled 0 filled_disabled n

/-- Enabled gap yields an injective trajectory, without new axioms. -/
theorem runAt_gap_injective : Function.Injective (runAt 1) := by
  intro m n h
  apply ChitioniRecursiveClosure35.orbit_injective
  simpa only [runAt_gap] using h

/-- Gated-model contrast: open evolves injectively; closed is fixed. -/
theorem gated_contrast :
    Function.Injective (runAt 1) ∧
    (∀ n : Nat, runAt 0 n = runAt 0 0) := by
  constructor
  · exact runAt_gap_injective
  · intro n
    rw [runAt_filled n]
    rfl

/-- Important negative control: the SAME depth-incrementing extension
    is non-returning without consulting Pascal gaps at all.
    Thus gap necessity is NOT a theorem of the bare state dynamics. -/
theorem ungated_nonreturn_counterexample :
    ∃ f : CompleteState → CompleteState,
      ∀ s : CompleteState, f (f s) ≠ s := by
  exact ⟨extend, ChitioniRecursiveClosure35.complete_two_step_no_return⟩

/-!
## Verdict

- The Pascal-mod-3 control is the source of the TRUE/FALSE gate.
- Given our explicit gate-respecting rule, no gap implies no advance.
- The exact same ungated transition remains non-absorbing, proving that
  bare recurrence + local spinor flip do not require a gap.
- Therefore the substantive next obligation is an INDEPENDENT theorem
  proving that all canonical admissible heptaflake transitions must
  satisfy the gate-respecting rule, not just defining them to do so.
- There is still no zeta/xi correspondence or RH implication.
-/
end KTLean.Riemann.ChitioniGapNecessity36

#print axioms KTLean.Riemann.ChitioniGapNecessity36.gap_enabled
#print axioms KTLean.Riemann.ChitioniGapNecessity36.filled_disabled
#print axioms KTLean.Riemann.ChitioniGapNecessity36.runAt_gap
#print axioms KTLean.Riemann.ChitioniGapNecessity36.runAt_const_of_disabled
#print axioms KTLean.Riemann.ChitioniGapNecessity36.runAt_gap_injective
#print axioms KTLean.Riemann.ChitioniGapNecessity36.gated_contrast
#print axioms KTLean.Riemann.ChitioniGapNecessity36.ungated_nonreturn_counterexample
