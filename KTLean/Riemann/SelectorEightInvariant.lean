
import KTLean.CayleyDicksonQuaternion
import Mathlib.Tactic

/-!
# Eight-Selector Norm Invariance

Formal status:
An algebraic invariance theorem and a
nonuniqueness test.

All eight quaternion selectors preserve
the norm-composition law.

We also prove that arbitrary finite sequences
of unit-quaternion selector operations preserve
norm, without selecting a particular sequence.

No Riemann Hypothesis assumptions.
-/

open scoped Quaternion

namespace KTLean.Riemann

abbrev Selector8 :=
  CayleyDicksonQuaternion.MultiplicationSelector

abbrev Q8 := ℍ[ℚ]

/-- Quaternion basis elements used for testing. -/
def testI8 : Q8 := ⟨0, 1, 0, 0⟩
def testJ8 : Q8 := ⟨0, 0, 1, 0⟩

/-- Conjugation does not alter quaternion norm. -/
theorem conjBit_norm
    (b : CayleyDicksonQuaternion.ConjBit)
    (q : Q8) :
    Quaternion.normSq
      (CayleyDicksonQuaternion.applyConjBit b q) =
        Quaternion.normSq q := by
  cases b <;>
    simp [CayleyDicksonQuaternion.applyConjBit]

/--
Every multiplication selector obeys the
same quaternion norm-composition law.
-/
theorem all_selectors_preserve_composition
    (s : Selector8) (q r : Q8) :
    Quaternion.normSq
      (CayleyDicksonQuaternion.runSelector s q r) =
        Quaternion.normSq q *
          Quaternion.normSq r := by
  unfold CayleyDicksonQuaternion.runSelector
  rw [conjBit_norm]
  rw [Quaternion.normSq.map_mul]
  rw [conjBit_norm, conjBit_norm]

/-- A nonzero pair cannot collapse locally. -/
theorem selector_noncollapse
    (s : Selector8) (q r : Q8)
    (hq : q ≠ 0) (hr : r ≠ 0) :
    CayleyDicksonQuaternion.runSelector s q r ≠ 0 := by
  intro hz

  have hqNorm : Quaternion.normSq q ≠ 0 :=
    (Quaternion.normSq_ne_zero).2 hq

  have hrNorm : Quaternion.normSq r ≠ 0 :=
    (Quaternion.normSq_ne_zero).2 hr

  have hprod :
      Quaternion.normSq q *
        Quaternion.normSq r = 0 := by
    calc
      Quaternion.normSq q * Quaternion.normSq r =
          Quaternion.normSq
            (CayleyDicksonQuaternion.runSelector s q r) :=
        (all_selectors_preserve_composition s q r).symm
      _ = 0 := by rw [hz]; simp

  exact (mul_ne_zero hqNorm hrNorm) hprod

/-- Two permitted selectors are not identical. -/
theorem selectors_can_differ :
    CayleyDicksonQuaternion.runSelector
        CayleyDicksonQuaternion.selector000
        testI8 testJ8 ≠
    CayleyDicksonQuaternion.runSelector
        CayleyDicksonQuaternion.selector111
        testI8 testJ8 := by
  rw [
    CayleyDicksonQuaternion.runSelector_000,
    CayleyDicksonQuaternion.runSelector_111
  ]
  intro h
  have hk := congrArg (fun q : Q8 => q.imK) h
  norm_num [testI8, testJ8, Quaternion.imK_mul] at hk

/-- The fixed quaternion multiplier has unit norm. -/
theorem testI8_unit_norm :
    Quaternion.normSq testI8 = 1 := by
  norm_num [testI8, Quaternion.normSq_def']

/--
Apply any finite sequence of selectors,
using a fixed unit quaternion for each step.
-/
def selectorEvolution :
    List Selector8 → Q8 → Q8
  | [], q => q
  | s :: ss, q =>
      selectorEvolution ss
        (CayleyDicksonQuaternion.runSelector s q testI8)

/--
The quaternion norm survives every finite
sequence, regardless of which selectors occur
or in what order.
-/
theorem norm_survives_every_sequence :
    ∀ (ss : List Selector8) (q : Q8),
      Quaternion.normSq (selectorEvolution ss q) =
        Quaternion.normSq q := by
  intro ss
  induction ss with
  | nil =>
      intro q
      rfl
  | cons s ss ih =>
      intro q
      change
        Quaternion.normSq
          (selectorEvolution ss
            (CayleyDicksonQuaternion.runSelector s q testI8)) =
          Quaternion.normSq q
      calc
        Quaternion.normSq
          (selectorEvolution ss
            (CayleyDicksonQuaternion.runSelector s q testI8)) =
            Quaternion.normSq
              (CayleyDicksonQuaternion.runSelector s q testI8) :=
          ih _
        _ = Quaternion.normSq q *
              Quaternion.normSq testI8 :=
          all_selectors_preserve_composition s q testI8
        _ = Quaternion.normSq q := by
          rw [testI8_unit_norm, mul_one]

end KTLean.Riemann

#print axioms KTLean.Riemann.conjBit_norm
#print axioms KTLean.Riemann.all_selectors_preserve_composition
#print axioms KTLean.Riemann.selector_noncollapse
#print axioms KTLean.Riemann.selectors_can_differ
#print axioms KTLean.Riemann.norm_survives_every_sequence
