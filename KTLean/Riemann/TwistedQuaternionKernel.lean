
import KTLean.BraidedQuaternion
import Mathlib.Tactic

/-!
# Twisted Quaternion Kernel

A small, explicit nonassociativity witness.

Formal status:
Structural theorem about the existing
Cayley-Dickson and Pascal-routed products.

This does NOT yet prove that the Pascal
routing law is uniquely forced by KT.
-/

open scoped Quaternion

namespace KTLean.Riemann

abbrev Q := ℍ[ℚ]

abbrev Carrier8 :=
  CayleyDicksonQuaternion.Carrier (R := ℚ)

/-- Two imaginary quaternion units. -/
def qi : Q := ⟨0, 1, 0, 0⟩
def qj : Q := ⟨0, 0, 1, 0⟩

/-- The left-parenthesized product. -/
def leftBracket (a b : Q) : Carrier8 :=
  CayleyDicksonQuaternion.cdMul
    (CayleyDicksonQuaternion.cdMul
      (CayleyDicksonQuaternion.e0 a)
      (CayleyDicksonQuaternion.e0 b))
    (CayleyDicksonQuaternion.e1 1)

/-- The right-parenthesized product. -/
def rightBracket (a b : Q) : Carrier8 :=
  CayleyDicksonQuaternion.cdMul
    (CayleyDicksonQuaternion.e0 a)
    (CayleyDicksonQuaternion.cdMul
      (CayleyDicksonQuaternion.e0 b)
      (CayleyDicksonQuaternion.e1 1))

/--
For this crossed-block configuration,
associativity holds exactly when the
two quaternion factors commute.
-/
theorem bracket_eq_iff_commute (a b : Q) :
    leftBracket a b = rightBracket a b ↔
      a * b = b * a := by
  simp only [
    leftBracket,
    rightBracket,
    CayleyDicksonQuaternion.cdMul_e0_e0,
    CayleyDicksonQuaternion.cdMul_e0_e1,
    one_mul
  ]
  simp [CayleyDicksonQuaternion.e1]

/-- i and j do not commute. -/
theorem qi_qj_noncommute :
    qi * qj ≠ qj * qi := by
  intro h
  have hk :=
    congrArg (fun q : Q => q.imK) h
  norm_num [qi, qj, Quaternion.imK_mul] at hk

/-- A concrete nonassociative witness. -/
theorem nonassociative_witness :
    leftBracket qi qj ≠ rightBracket qi qj := by
  intro h
  exact qi_qj_noncommute
    ((bracket_eq_iff_commute qi qj).mp h)

/--
The same witness survives the existing
Pascal-controlled routed multiplication.
-/
theorem pascal_routed_nonassociative :
    BraidedQuaternion.pascalRoutedMul
      (BraidedQuaternion.pascalRoutedMul
        (CayleyDicksonQuaternion.e0 qi)
        (CayleyDicksonQuaternion.e0 qj))
      (CayleyDicksonQuaternion.e1 1)
    ≠
    BraidedQuaternion.pascalRoutedMul
      (CayleyDicksonQuaternion.e0 qi)
      (BraidedQuaternion.pascalRoutedMul
        (CayleyDicksonQuaternion.e0 qj)
        (CayleyDicksonQuaternion.e1 1)) := by
  simp only [BraidedQuaternion.pascalRoutedMul_eq_cdMul]
  exact nonassociative_witness

end KTLean.Riemann

#print axioms KTLean.Riemann.bracket_eq_iff_commute
#print axioms KTLean.Riemann.nonassociative_witness
#print axioms KTLean.Riemann.pascal_routed_nonassociative
