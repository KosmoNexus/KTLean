import KTLean.Riemann.ConcreteQuaternionicPhase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Riemann Module 44 — A test of quaternionic phase addition at scale two

Module 24 supplies eight unit phases. Here we test the proposed update
`x ↦ x + x*u` for a fixed phase u, treating it as a candidate for one
arithmetic doubling in Module 43. The update and that identification are
modeling choices. Its norm gain and the restrictions on its complex modes
are consequences of the existing quaternionic operations.
-/

namespace KTLean.Riemann.KTQuaternionicScaleTest44

open scoped Quaternion

/-- Add the original amplitude to its phase-rotated value. -/
noncomputable def phaseSum (p : Q8Phase) (x : HQ) : HQ := x + x * q8ConcreteValue p

private theorem phaseSum_eq_mul (p : Q8Phase) (x : HQ) :
    phaseSum p x = x * (1 + q8ConcreteValue p) := by
  rw [mul_add, mul_one, phaseSum]

/-- All six signed imaginary phases give gain two. The positive and
negative real units give gain four and zero respectively. -/
theorem phase_factor_gain (p : Q8Phase) :
    Quaternion.normSq (1 + q8ConcreteValue p) =
      if p.2 = (false, false) then (if p.1 then 0 else 4) else 2 := by
  rw [Quaternion.normSq_add, q8_concrete_norm]
  simp only [map_one, one_mul, Quaternion.re_star]
  rcases p with ⟨s, a, b⟩
  cases s <;> cases a <;> cases b <;>
    norm_num [q8ConcreteValue, q8ConcreteBasis] <;> rfl

theorem phaseSum_energy (p : Q8Phase) (hp : p.2 ≠ (false, false)) (x : HQ) :
    Quaternion.normSq (phaseSum p x) = 2 * Quaternion.normSq x := by
  rw [phaseSum_eq_mul, Quaternion.normSq.map_mul, phase_factor_gain, if_neg hp, mul_comm]

/-- Applying the step to both coordinates of a unit pair and then
normalizing preserves its existing quaternionic Hopf projection. -/
theorem phaseSum_normalized_hopf (p : Q8Phase) (hp : p.2 ≠ (false, false))
    (x : QuaternionicS7) :
    ∃ y : QuaternionicS7,
      y.1 = ((Real.sqrt 2)⁻¹ • phaseSum p x.1.1, (Real.sqrt 2)⁻¹ • phaseSum p x.1.2) ∧
        quaternionicHopf y = quaternionicHopf x := by
  let w := 1 + q8ConcreteValue p
  have hw : Quaternion.normSq w = 2 := by simpa [w, hp] using phase_factor_gain p
  let u : UnitQuaternion :=
    ⟨(Real.sqrt 2)⁻¹ • w, by
      rw [Quaternion.normSq_smul, hw, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num⟩
  refine ⟨quaternionicRightMultiplyS7 u x, ?_, quaternionic_hopf_right_invariant u x⟩
  simp only [phaseSum_eq_mul]
  exact Prod.ext (Algebra.mul_smul_comm (R := ℝ) _ _ _) (Algebra.mul_smul_comm (R := ℝ) _ _ _)

/-- Each noncentral phase acts as a quarter-turn. -/
private theorem phase_square (p : Q8Phase) (hp : p.2 ≠ (false, false)) :
    q8ConcreteValue p * q8ConcreteValue p = -1 := by
  have h : q8Product p p = q8MinusOne := by
    rcases p with ⟨s, a, b⟩
    cases s <;> cases a <;> cases b <;> first | rfl | contradiction
  rw [← q8_concrete_value_product, h]
  rfl

/-- A nonzero additive complex observation of this update can have only
the two multipliers 1+i and 1-i. The result holds for all six phase choices. -/
theorem phaseSum_multiplier {p : Q8Phase} (hp : p.2 ≠ (false, false))
    (A : HQ →+ ℂ) {c : ℂ} (nonzero : ∃ x, A x ≠ 0)
    (mode : ∀ x, A (phaseSum p x) = c * A x) :
    c = 1 + Complex.I ∨ c = 1 - Complex.I := by
  obtain ⟨x, hx⟩ := nonzero
  have rotate (y : HQ) : A (y * q8ConcreteValue p) = (c - 1) * A y := by
    have h := mode y
    rw [phaseSum, map_add] at h
    linear_combination h
  have twice := rotate (x * q8ConcreteValue p)
  rw [mul_assoc, phase_square p hp, rotate x] at twice
  have hneg : x * (-1 : HQ) = -x := mul_neg_one x
  rw [hneg, map_neg] at twice
  have hzero : ((c - 1) ^ 2 + 1) * A x = 0 := by linear_combination -twice
  have poly := (mul_eq_zero.mp hzero).resolve_right hx
  have hfactor : (c - (1 + Complex.I)) * (c - (1 - Complex.I)) = 0 := by
    calc
      _ = (c - 1)^2 - Complex.I^2 := by ring
      _ = 0 := by simpa [Complex.I_sq] using poly
  exact (mul_eq_zero.mp hfactor).imp sub_eq_zero.mp sub_eq_zero.mp

/-- Between imaginary heights 14 and 15 every dyadic mode lies strictly in
the left half-plane, independently of its real exponent. -/
theorem dyadic_real_part_neg {ρ : ℂ} (hlo : 14 ≤ ρ.im) (hhi : ρ.im ≤ 15) :
    ((2 : ℂ) ^ ρ).re < 0 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlo' := mul_le_mul_of_nonneg_left hlo hlog
  have hhi' := mul_le_mul_of_nonneg_left hhi hlog
  have hcos : Real.cos (Real.log 2 * ρ.im) < 0 := by
    rw [← Real.cos_sub_two_pi]
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · linarith only [hlo', Real.log_two_gt_d9, Real.pi_lt_d2]
    · linarith only [hhi', Real.log_two_lt_d9, Real.pi_gt_three]
  have hlogC : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    simp
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), Complex.exp_re]
  apply mul_neg_of_pos_of_neg (Real.exp_pos _)
  simpa only [hlogC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] using hcos

/-- This candidate cannot carry a scale-two zeta multiplier at any height
between 14 and 15. This conditional statement requires no zeta-zero data. -/
theorem no_phaseSum_mode_at_height_14_to_15
    {ρ : ℂ} (hlo : 14 ≤ ρ.im) (hhi : ρ.im ≤ 15)
    {p : Q8Phase} (hp : p.2 ≠ (false, false))
    (A : HQ →+ ℂ) (nonzero : ∃ x, A x ≠ 0) :
    ¬ ∀ x, A (phaseSum p x) = (2 : ℂ) ^ ρ * A x := by
  intro mode
  have hneg := dyadic_real_part_neg hlo hhi
  rcases phaseSum_multiplier hp A nonzero mode with h | h <;>
    rw [h] at hneg <;> norm_num at hneg

end KTLean.Riemann.KTQuaternionicScaleTest44

open KTLean.Riemann.KTQuaternionicScaleTest44

#print axioms phase_factor_gain
#print axioms phaseSum_energy
#print axioms phaseSum_normalized_hopf
#print axioms phaseSum_multiplier
#print axioms no_phaseSum_mode_at_height_14_to_15
