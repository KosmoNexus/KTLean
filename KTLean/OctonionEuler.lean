import KTLean.OctonionComplexPlanes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Euler's identity in each of the seven planes

Verified with Lean 4.31.0. Frozen statements 17 to 26 are unchanged.

Over the real numbers, `turn k θ = cos θ · 1 + sin θ · e_k` is the
rotation by `θ` in the plane of the unit `e_k`. This module shows:

* turns in one plane compose by adding angles (17);
* `turn k θ` is the complex number `exp (θ i)` carried into the plane (18),
  and the carrying map respects multiplication (19);
* Euler's identity `exp (π i) + 1 = 0` holds in every plane (20, 21);
* the half turn is the same element `-1` in all seven planes (22);
* the quarter turn is the unit itself (23), and quarter-turn products
  follow the signed unit multiplication table (24);
* the zero turn and the full turn are the identity (25, 26).

Scope. The exponential used here is the complex exponential, carried into
each plane by a multiplication-preserving map. No power series is defined
on the eight-dimensional carrier itself.

The seven complex planes correspond to the nonzero indices. At index 0,
`plane 0 a b = (a + b) • unit 0` is degenerate; the multiplication and
coordinate-independence statements correctly require a nonzero index.
-/

open scoped Quaternion

namespace OctonionEuler

open OctonionUnits OctonionComplexPlanes

/-- The element `cos θ · 1 + sin θ · e_k`. -/
noncomputable def turn (k : Fin 8) (θ : ℝ) :
    CayleyDicksonQuaternion.Carrier (R := ℝ) :=
  plane k (Real.cos θ) (Real.sin θ)

/-- A complex number carried into the plane of the unit `e_k`. -/
noncomputable def carry (k : Fin 8) (z : ℂ) :
    CayleyDicksonQuaternion.Carrier (R := ℝ) :=
  plane k z.re z.im

/--
FROZEN STATEMENT 17.
Turns in the plane of one imaginary unit compose by adding angles.
-/
theorem turn_add (k : Fin 8) (hk : k ≠ 0) (α β : ℝ) :
    turn k (α + β) =
      CayleyDicksonQuaternion.cdMul (R := ℝ) (turn k α) (turn k β) := by
  unfold turn
  rw [plane_mul k hk, Real.cos_add, Real.sin_add,
    add_comm (Real.sin α * Real.cos β)]

/--
FROZEN STATEMENT 18.
A turn is the complex exponential carried into the plane.
-/
theorem turn_eq_carry_exp (k : Fin 8) (θ : ℝ) :
    turn k θ = carry k (Complex.exp ((θ : ℂ) * Complex.I)) := by
  simp [turn, carry, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/--
FROZEN STATEMENT 19.
Carrying into the plane of an imaginary unit respects multiplication.
-/
theorem carry_mul (k : Fin 8) (hk : k ≠ 0) (z w : ℂ) :
    carry k (z * w) =
      CayleyDicksonQuaternion.cdMul (R := ℝ) (carry k z) (carry k w) := by
  unfold carry
  rw [plane_mul k hk, Complex.mul_re, Complex.mul_im]

/--
FROZEN STATEMENT 20.
Euler's identity in the plane of each unit: `exp (π i) + 1` is carried to 0.
-/
theorem euler_identity (k : Fin 8) :
    carry k (Complex.exp ((Real.pi : ℂ) * Complex.I) + 1) = 0 := by
  rw [Complex.exp_pi_mul_I]
  simp [carry, plane]

/--
FROZEN STATEMENT 21.
The half turn in the plane of each unit is minus the identity.
-/
theorem half_turn (k : Fin 8) :
    turn k Real.pi =
      -(unit 0 : CayleyDicksonQuaternion.Carrier (R := ℝ)) := by
  simp [turn, plane]

/--
FROZEN STATEMENT 22.
The half turns of all the planes are one and the same element.
-/
theorem half_turns_coincide (a b : Fin 8) :
    turn a Real.pi = turn b Real.pi := by
  rw [half_turn a, half_turn b]

/--
FROZEN STATEMENT 23.
The quarter turn in the plane of a unit is that unit.
-/
theorem quarter_turn (k : Fin 8) :
    turn k (Real.pi / 2) =
      (unit k : CayleyDicksonQuaternion.Carrier (R := ℝ)) := by
  simp [turn, plane]

/--
FROZEN STATEMENT 24.
Two quarter turns multiply according to the signed unit table.
For distinct nonzero indices, the output index is a third imaginary unit.
-/
theorem quarter_turns_close (a b : Fin 8) :
    CayleyDicksonQuaternion.cdMul (R := ℝ)
        (turn a (Real.pi / 2)) (turn b (Real.pi / 2)) =
      signed (prodNeg a b) (turn (prodIndex a b) (Real.pi / 2)) := by
  rw [quarter_turn a, quarter_turn b, quarter_turn (prodIndex a b)]
  exact cdMul_unit a b

/-- FROZEN STATEMENT 25. The zero turn is the identity. -/
theorem turn_zero (k : Fin 8) :
    turn k 0 = (unit 0 : CayleyDicksonQuaternion.Carrier (R := ℝ)) := by
  simp [turn, plane]

/-- FROZEN STATEMENT 26. The full turn is the identity. -/
theorem full_turn (k : Fin 8) :
    turn k (2 * Real.pi) =
      (unit 0 : CayleyDicksonQuaternion.Carrier (R := ℝ)) := by
  simp [turn, plane]

end OctonionEuler
