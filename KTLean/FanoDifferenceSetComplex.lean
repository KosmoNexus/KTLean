import KTLean.FanoDifferenceSet
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Fano difference-set spectrum over the complex numbers

## Formal status

**Level 1 - Realization of the exact spectral identity of
`FanoDifferenceSet` over the complex numbers.**

## Developmental predecessor

`FanoDifferenceSet`

The preceding module proves, for a root `xi` of the seventh cyclotomic
polynomial in any commutative ring,

    S(xi, i) * S(xi^6, i) = 2

for the character sum `S` of every cyclic Fano line.

Over the complex numbers `xi^6` is the complex conjugate of `xi`, so the
product is the squared modulus. With

    omega = exp (2 pi i / 7),

this module proves, for `j = 1, ..., 6` and each of the seven lines,

    | omega^(j i) + omega^(j (i+1)) + omega^(j (i+3)) |^2 = 2.

The value `2` is `k - lambda` for the `(7, 3, 1)` difference set. It is
the same for every line and every nontrivial character. The module makes
no physical claim.
-/

namespace FanoDifferenceSetComplex

open FanoDifferenceSet


/--
In a commutative domain, a primitive seventh root of unity is a root of
the seventh cyclotomic polynomial.
-/
theorem isSeventhCyclotomicRoot_of_isPrimitiveRoot
    {K : Type*} [CommRing K] [IsDomain K]
    {ζ : K}
    (hζ : IsPrimitiveRoot ζ 7) :
    IsSeventhCyclotomicRoot ζ := by
  have h7 : ζ ^ 7 = 1 := hζ.pow_eq_one
  have hne : ζ ≠ 1 := hζ.ne_one (by norm_num)
  have hprod :
      (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) = 0 := by
    linear_combination h7
  rcases mul_eq_zero.mp hprod with h1 | h2
  · have hone : ζ = 1 := by linear_combination h1
    exact absurd hone hne
  · exact h2


/--
A complex root of the seventh cyclotomic polynomial has squared modulus
one.
-/
theorem normSq_eq_one
    {ξ : ℂ}
    (h : IsSeventhCyclotomicRoot ξ) :
    Complex.normSq ξ = 1 := by
  have h7 : ξ ^ 7 = 1 := pow_seven_eq_one h
  have hpow : Complex.normSq ξ ^ 7 = 1 := by
    rw [← map_pow Complex.normSq ξ 7, h7, Complex.normSq_one]
  exact
    (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg ξ)
      (by norm_num : (7 : ℕ) ≠ 0)).mp hpow


/--
For a complex root of the seventh cyclotomic polynomial, the complex
conjugate is the sixth power, which is the inverse.
-/
theorem conj_eq_pow_six
    {ξ : ℂ}
    (h : IsSeventhCyclotomicRoot ξ) :
    (starRingEnd ℂ) ξ = ξ ^ 6 := by
  have h7 : ξ ^ 7 = 1 := pow_seven_eq_one h
  have hmul : ξ * (starRingEnd ℂ) ξ = 1 := by
    rw [Complex.mul_conj, normSq_eq_one h, Complex.ofReal_one]
  linear_combination (ξ ^ 6) * hmul - ((starRingEnd ℂ) ξ) * h7


/--
Complex conjugation carries the character sum at `ξ` to the character
sum at the inverse root.
-/
theorem conj_lineCharacterSum
    {ξ : ℂ}
    (h : IsSeventhCyclotomicRoot ξ)
    (i : Fano.Point) :
    (starRingEnd ℂ) (lineCharacterSum ξ i) =
      lineCharacterSum (ξ ^ 6) i := by
  simp only [lineCharacterSum, map_add, map_pow, conj_eq_pow_six h]


/--
For a complex root `ξ` of the seventh cyclotomic polynomial, the
character sum of every cyclic Fano line has squared modulus `2`.
-/
theorem normSq_lineCharacterSum
    {ξ : ℂ}
    (h : IsSeventhCyclotomicRoot ξ)
    (i : Fano.Point) :
    Complex.normSq (lineCharacterSum ξ i) = 2 := by
  have hprod :
      lineCharacterSum ξ i * lineCharacterSum (ξ ^ 6) i = 2 :=
    lineCharacterSum_mul_inverse h i
  have hcast :
      ((Complex.normSq (lineCharacterSum ξ i) : ℝ) : ℂ) = 2 := by
    rw [← Complex.mul_conj, conj_lineCharacterSum h i, hprod]
  exact_mod_cast hcast


/--
The standard primitive seventh root of unity `exp (2 pi i / 7)`.
-/
noncomputable def primitiveSeventhRoot : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ))


/--
`primitiveSeventhRoot` is a primitive seventh root of unity.
-/
theorem primitiveSeventhRoot_isPrimitiveRoot :
    IsPrimitiveRoot primitiveSeventhRoot 7 :=
  Complex.isPrimitiveRoot_exp 7 (by norm_num)


/--
`primitiveSeventhRoot` is a root of the seventh cyclotomic polynomial.
-/
theorem primitiveSeventhRoot_isSeventhCyclotomicRoot :
    IsSeventhCyclotomicRoot primitiveSeventhRoot :=
  isSeventhCyclotomicRoot_of_isPrimitiveRoot
    primitiveSeventhRoot_isPrimitiveRoot


/--
The squared modulus of the character sum of every cyclic Fano line is
`2`, for each of the six nontrivial characters of the cyclic group of
order seven.

With `omega = exp (2 pi i / 7)`, `j = 1, ..., 6`, and any line index
`i`:

    | omega^(j i) + omega^(j (i+1)) + omega^(j (i+3)) |^2 = 2.
-/
theorem normSq_nontrivial_character_sum
    {j : ℕ}
    (hj0 : 0 < j)
    (hj7 : j < 7)
    (i : Fano.Point) :
    Complex.normSq
        (lineCharacterSum (primitiveSeventhRoot ^ j) i) = 2 :=
  normSq_lineCharacterSum
    (isSeventhCyclotomicRoot_pow
      primitiveSeventhRoot_isSeventhCyclotomicRoot hj0 hj7) i

end FanoDifferenceSetComplex


#check FanoDifferenceSetComplex.isSeventhCyclotomicRoot_of_isPrimitiveRoot
#check FanoDifferenceSetComplex.conj_eq_pow_six
#check FanoDifferenceSetComplex.normSq_lineCharacterSum
#check FanoDifferenceSetComplex.primitiveSeventhRoot_isPrimitiveRoot
#check FanoDifferenceSetComplex.normSq_nontrivial_character_sum
