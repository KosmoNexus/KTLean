import KTLean.OctonionUnits
import Mathlib.Tactic

/-!
# The seven complex planes inside the doubled quaternions

Verified with Lean 4.31.0. Frozen statements 13 to 16 are unchanged.

For each imaginary unit `e_k` (k = 1..7), the elements `a·1 + b·e_k`
form a plane. This module shows that the Cayley-Dickson product on that
plane is the multiplication rule of the complex numbers:

    (a + b e_k)(c + d e_k) = (a c - b d) + (a d + b c) e_k.

It holds over any commutative ring. Nothing here is specific to
Kosmoplex Theory.
-/

open scoped Quaternion

universe u

namespace OctonionComplexPlanes

open OctonionUnits

variable {R : Type u} [CommRing R]

/-- The element `a·1 + b·e_k` of the doubled quaternions. -/
def plane (k : Fin 8) (a b : R) : CayleyDicksonQuaternion.Carrier (R := R) :=
  a • (unit 0 : CayleyDicksonQuaternion.Carrier (R := R)) +
    b • (unit k : CayleyDicksonQuaternion.Carrier (R := R))

/--
FROZEN STATEMENT 13.
On the plane of an imaginary unit, the Cayley-Dickson product is complex
multiplication.

The hypothesis `k ≠ 0` is needed: the formula is not valid in general
for `k = 0`.
-/
theorem plane_mul (k : Fin 8) (hk : k ≠ 0) (a b c d : R) :
    CayleyDicksonQuaternion.cdMul (R := R) (plane k a b) (plane k c d) =
      plane k (a * c - b * d) (a * d + b * c) := by
  fin_cases k
  · exact (hk rfl).elim
  all_goals
    refine Prod.ext ?_ ?_ <;> ext <;>
      simp [plane, unit, qUnit, CayleyDicksonQuaternion.cdMul] <;> ring

/-- FROZEN STATEMENT 14. `1 + 0·e_k` is the identity unit. -/
theorem plane_one (k : Fin 8) :
    plane k (1 : R) 0 = (unit 0 : CayleyDicksonQuaternion.Carrier (R := R)) := by
  simp [plane]

/-- FROZEN STATEMENT 15. `0 + 1·e_k` is the unit `e_k`. -/
theorem plane_unit (k : Fin 8) :
    plane k (0 : R) 1 = (unit k : CayleyDicksonQuaternion.Carrier (R := R)) := by
  simp [plane]

/--
FROZEN STATEMENT 16.
On the plane of an imaginary unit the two coordinates are independent:
the plane is a faithful copy of pairs `(a, b)`.
-/
theorem plane_injective (k : Fin 8) (hk : k ≠ 0) (a b c d : R)
    (h : plane k a b = plane k c d) : a = c ∧ b = d := by
  fin_cases k
  · exact (hk rfl).elim
  all_goals
    simp [plane, unit, qUnit, Prod.ext_iff, Quaternion.ext_iff] at h
    exact h

end OctonionComplexPlanes
