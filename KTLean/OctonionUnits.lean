import KTLean.CayleyDicksonQuaternion
import Mathlib.Tactic

/-!
# Octonion units in the doubled quaternions

Verified with Lean 4.31.0. The frozen statements are unchanged.

This module names the eight basis units of the Cayley-Dickson carrier
`ℍ[R] × ℍ[R]` and records how `CayleyDicksonQuaternion.cdMul` multiplies them.

The index table and the sign table below were computed from the formula
of `cdMul` outside Lean. The theorem `cdMul_unit` verifies all 64 products
against the actual multiplication formula in Lean.

Nothing here is specific to Kosmoplex Theory. It is the standard fact that
the Cayley-Dickson double of the quaternions has eight units closed under
multiplication up to sign.
-/

open scoped Quaternion

universe u

namespace OctonionUnits

variable {R : Type u} [CommRing R]

/-- The four quaternion basis units 1, i, j, k. -/
def qUnit : Fin 4 → ℍ[R]
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩

/--
The eight units of the doubled quaternions.
Units 0 to 3 sit in the first block, units 4 to 7 in the second.
Unit 0 is the identity.
-/
def unit : Fin 8 → CayleyDicksonQuaternion.Carrier (R := R)
  | 0 => (qUnit 0, 0)
  | 1 => (qUnit 1, 0)
  | 2 => (qUnit 2, 0)
  | 3 => (qUnit 3, 0)
  | 4 => (0, qUnit 0)
  | 5 => (0, qUnit 1)
  | 6 => (0, qUnit 2)
  | 7 => (0, qUnit 3)

/-- Index of the unit that the product of two units is plus or minus. -/
def prodIndex : Fin 8 → Fin 8 → Fin 8 :=
  ![
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]
  ]

/-- `true` when the product of two units carries a minus sign. -/
def prodNeg : Fin 8 → Fin 8 → Bool :=
  ![
    ![false, false, false, false, false, false, false, false],
    ![false, true, false, true, false, true, true, false],
    ![false, true, true, false, false, false, true, true],
    ![false, false, true, true, false, true, false, true],
    ![false, true, true, true, true, false, false, false],
    ![false, false, true, false, true, true, true, false],
    ![false, false, false, true, true, false, true, true],
    ![false, true, false, false, true, true, false, true]
  ]

/-- Apply a sign flag. -/
def signed (negative : Bool)
    (x : CayleyDicksonQuaternion.Carrier (R := R)) :
    CayleyDicksonQuaternion.Carrier (R := R) :=
  if negative then -x else x

/--
FROZEN STATEMENT 1.
The Cayley-Dickson product of two units is the tabulated unit with the
tabulated sign.

Proof: 64 cases, each checked by simplification of the Cayley-Dickson
product and quaternion coordinates.
-/
theorem cdMul_unit (a b : Fin 8) :
    CayleyDicksonQuaternion.cdMul (R := R) (unit a) (unit b) =
      signed (prodNeg a b) (unit (prodIndex a b)) := by
  fin_cases a <;> fin_cases b <;>
    simp [unit, qUnit, signed, prodIndex, prodNeg,
      CayleyDicksonQuaternion.cdMul] <;>
    (ext <;> simp)

/-
The remaining statements concern only the two finite tables and are
proved with `decide`.
-/

/-- FROZEN STATEMENT 2. Unit 0 is a two-sided identity. -/
theorem unit_zero_identity :
    ∀ a : Fin 8,
      prodIndex 0 a = a ∧ prodNeg 0 a = false ∧
      prodIndex a 0 = a ∧ prodNeg a 0 = false := by
  decide

/-- FROZEN STATEMENT 3. Each imaginary unit squares to minus the identity. -/
theorem imaginary_unit_sq :
    ∀ a : Fin 8, a ≠ 0 → prodIndex a a = 0 ∧ prodNeg a a = true := by
  decide

/--
FROZEN STATEMENT 4. Distinct imaginary units anticommute:
same resulting unit, opposite sign.
-/
theorem imaginary_units_anticommute :
    ∀ a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b →
      prodIndex a b = prodIndex b a ∧ prodNeg a b ≠ prodNeg b a := by
  decide

/--
FROZEN STATEMENT 5. The product of two distinct imaginary units is an
imaginary unit different from both.
-/
theorem imaginary_product_is_third :
    ∀ a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b →
      prodIndex a b ≠ 0 ∧ prodIndex a b ≠ a ∧ prodIndex a b ≠ b := by
  decide

end OctonionUnits
