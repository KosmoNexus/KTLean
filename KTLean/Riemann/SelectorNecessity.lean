
import KTLean.CayleyDicksonQuaternion
import Mathlib.Tactic

/-!
# Selector Necessity

Formal status: conditional structural theorem.

The routing law and negative twist sign are fixed.
We vary only the right-input conjugation in the
second-first block interaction.

We test whether excluding zero divisors forces
the conjugated choice.

This is not yet a uniqueness theorem for all
eight quaternion multiplication selectors.
-/

open scoped Quaternion

namespace KTLean.Riemann

abbrev SelectorQ := ℍ[ℚ]

abbrev SelectorCarrier :=
  CayleyDicksonQuaternion.Carrier (R := ℚ)

/-- An imaginary quaternion unit. -/
def selectorI : SelectorQ :=
  ⟨0, 1, 0, 0⟩

/-- Its square is negative one. -/
theorem selectorI_sq :
    selectorI * selectorI = (-1 : SelectorQ) := by
  apply Quaternion.ext <;>
    norm_num [
      selectorI,
      Quaternion.re_mul,
      Quaternion.imI_mul,
      Quaternion.imJ_mul,
      Quaternion.imK_mul
    ]

/--
Two candidate products differing in one
conjugation choice.
-/
def candidateProduct
    (useConjugation : Bool)
    (x y : SelectorCarrier) :
    SelectorCarrier :=
  (
    x.1 * y.1 - star y.2 * x.2,
    y.2 * x.1 +
      x.2 * (if useConjugation then star y.1 else y.1)
  )

/-- Two concrete test states. -/
def witnessX : SelectorCarrier :=
  (1, selectorI)

def witnessY : SelectorCarrier :=
  (selectorI, 1)

/-- The first test state is nonzero. -/
theorem witnessX_ne_zero :
    witnessX ≠ 0 := by
  intro h
  have hf :=
    congrArg (fun x : SelectorCarrier => x.1) h
  have h1 : (1 : SelectorQ) = 0 := by
    simpa [witnessX] using hf
  exact one_ne_zero h1

/-- The second test state is nonzero. -/
theorem witnessY_ne_zero :
    witnessY ≠ 0 := by
  intro h
  have hs :=
    congrArg (fun x : SelectorCarrier => x.2) h
  have h1 : (1 : SelectorQ) = 0 := by
    simpa [witnessY] using hs
  exact one_ne_zero h1

/--
Without conjugation, two nonzero states
multiply to zero.
-/
theorem missing_conjugation_collapses :
    candidateProduct false witnessX witnessY = 0 := by
  apply Prod.ext
  · change
      (1 : SelectorQ) * selectorI -
        star (1 : SelectorQ) * selectorI = 0
    simp
  · change
      (1 : SelectorQ) * 1 +
        selectorI * selectorI = 0
    rw [selectorI_sq]
    simp

/--
The conjugated candidate reproduces the
existing Cayley-Dickson product.
-/
theorem conjugation_recovers_cd
    (x y : SelectorCarrier) :
    candidateProduct true x y =
      CayleyDicksonQuaternion.cdMul x y := by
  rfl

/--
The structural no-zero-divisor requirement.
-/
def NoZeroDivisors
    (useConjugation : Bool) : Prop :=
  ∀ x y : SelectorCarrier,
    x ≠ 0 →
    y ≠ 0 →
    candidateProduct useConjugation x y ≠ 0

/--
No zero divisors forces the conjugated
choice within this two-candidate family.
-/
theorem no_zero_divisors_forces_conjugation
    (useConjugation : Bool)
    (h : NoZeroDivisors useConjugation) :
    useConjugation = true := by
  cases useConjugation with
  | false =>
      exact False.elim
        ((h witnessX witnessY
            witnessX_ne_zero
            witnessY_ne_zero)
          missing_conjugation_collapses)
  | true =>
      rfl

end KTLean.Riemann

#print axioms KTLean.Riemann.selectorI_sq
#print axioms KTLean.Riemann.missing_conjugation_collapses
#print axioms KTLean.Riemann.conjugation_recovers_cd
#print axioms KTLean.Riemann.no_zero_divisors_forces_conjugation
