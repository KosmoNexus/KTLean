
import KTLean.Riemann.TwistedQuaternionKernel
import Mathlib.Tactic

/-!
# Necessity of the Quaternion Twist Sign

Formal status:
Conditional structural necessity theorem.

We vary one coefficient in the two-block product.
Norm preservation is the independent constraint.
We prove that this constraint forces t = -1.

This does not prove uniqueness among all
possible quaternion-block multiplication laws.
-/

open scoped Quaternion

namespace KTLean.Riemann

/-- A family of candidate quaternion-block products. -/
def trialTwist
    (t : ℚ) (x y : Carrier8) : Carrier8 :=
  (x.1 * y.1 + (t : Q) * (star y.2 * x.2),
   y.2 * x.1 + x.2 * star y.1)

/-- The natural sum-of-squares norm. -/
def normSq8 (x : Carrier8) : ℚ :=
  Quaternion.normSq x.1 + Quaternion.normSq x.2

/-- A simple state involving both quaternion blocks. -/
def diagonalState : Carrier8 := (1, 1)

theorem diagonal_norm :
    normSq8 diagonalState = 2 := by
  norm_num [normSq8, diagonalState,
    Quaternion.normSq_def']

/-- Calculate the trial product exactly. -/
theorem trial_diagonal (t : ℚ) :
    trialTwist t diagonalState diagonalState =
      (((1 + t : ℚ) : Q), (2 : Q)) := by
  apply Prod.ext
  · change
      (1 : Q) * 1 +
        (t : Q) * (star (1 : Q) * 1) =
        ((1 + t : ℚ) : Q)
    simp only [star_one, mul_one]
    exact (Quaternion.coe_add (1 : ℚ) t).symm
  · change
      (1 : Q) * 1 +
        (1 : Q) * star (1 : Q) = (2 : Q)
    norm_num

/-- Calculate its exact quadratic norm. -/
theorem trial_diagonal_norm (t : ℚ) :
    normSq8 (trialTwist t diagonalState diagonalState) =
      (1 + t)^2 + 4 := by

  have hscalar :
      Quaternion.normSq (((1 + t : ℚ) : Q)) =
        (1 + t)^2 := by
    exact Quaternion.normSq_coe (1 + t)

  have htwo :
      Quaternion.normSq (2 : Q) = (4 : ℚ) := by
    calc
      Quaternion.normSq (2 : Q) =
          (2 : ℚ)^2 :=
        Quaternion.normSq_natCast 2
      _ = 4 := by norm_num

  rw [trial_diagonal]

  change
    Quaternion.normSq (((1 + t : ℚ) : Q)) +
      Quaternion.normSq (2 : Q) =
        (1 + t)^2 + 4

  rw [hscalar, htwo]
/-- Norm preservation on the diagonal state
forces the coefficient to be exactly -1.
-/

theorem norm_constraint_forces_twist
    (t : ℚ)
    (h :
      normSq8 (trialTwist t diagonalState diagonalState) =
        normSq8 diagonalState * normSq8 diagonalState) :
    t = -1 := by

  have hnorm : (1 + t)^2 + 4 = (2 : ℚ) * 2 := by
    calc
      (1 + t)^2 + 4 =
          normSq8 (trialTwist t diagonalState diagonalState) :=
        (trial_diagonal_norm t).symm
      _ = normSq8 diagonalState * normSq8 diagonalState := h
      _ = (2 : ℚ) * 2 := by
        rw [diagonal_norm]

  have hz : (1 + t) * (1 + t) = 0 := by
    nlinarith [hnorm]

  rcases mul_eq_zero.mp hz with h0 | h0
  · linarith
  · linarith

/-- The diagonal norm test has exactly one solution. -/

theorem norm_constraint_iff (t : ℚ) :
    (normSq8 (trialTwist t diagonalState diagonalState) =
      normSq8 diagonalState * normSq8 diagonalState)
      ↔ t = -1 := by
  constructor
  · exact norm_constraint_forces_twist t
  · intro ht
    rw [ht]
    rw [trial_diagonal_norm, diagonal_norm]
    norm_num


/-- The positive twist fails the norm test. -/

theorem positive_twist_fails :
    normSq8
        (trialTwist 1 diagonalState diagonalState)
      ≠
    normSq8 diagonalState * normSq8 diagonalState := by
  intro h
  have ht : (1 : ℚ) = -1 :=
    norm_constraint_forces_twist 1 h
  norm_num at ht

/--
The uniquely selected negative coefficient
recovers the existing Cayley-Dickson product.
-/
theorem negative_twist_eq_cd
    (x y : Carrier8) :
    trialTwist (-1) x y =
      CayleyDicksonQuaternion.cdMul x y := by
  apply Prod.ext
  · simp [trialTwist,
      CayleyDicksonQuaternion.cdMul,
      sub_eq_add_neg]
  · rfl

end KTLean.Riemann

#print axioms KTLean.Riemann.norm_constraint_forces_twist
#print axioms KTLean.Riemann.norm_constraint_iff
#print axioms KTLean.Riemann.positive_twist_fails
#print axioms KTLean.Riemann.negative_twist_eq_cd
