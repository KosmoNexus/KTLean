import KTLean.Fano
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# The cyclic Fano lines as planar difference sets

## Formal status

**Level 1 - Concrete finite property of the seven cyclic Fano lines,
with an exact polynomial consequence.**

## Developmental predecessor

`Fano`

The preceding module constructs the seven cyclic lines

    line i = {i, i+1, i+3} mod 7.

This module proves three things about them.

1. Every line is a translate of the base block `{0, 1, 3}`.

2. Every line is a planar difference set with parameters
   `(v, k, lambda) = (7, 3, 1)`. Among the nine ordered pairs of points
   of a line, the difference `0` occurs three times and each of the six
   nonzero residues modulo seven occurs exactly once.

3. Let `xi` be a root of the seventh cyclotomic polynomial in any
   commutative ring, and let

       S(xi, i) = xi^i + xi^(i+1) + xi^(i+3)

   be the character sum of the line at `i`. Then

       S(xi, i) * S(xi^6, i) = 2 = k - lambda.

   Because `xi^6` is the inverse of `xi`, this is the algebraic form of
   the statement that the squared modulus of the character sum is `2`.
   If `zeta` is such a root then so is `zeta^j` for `j = 1, ..., 6`, so
   the identity holds for all six nontrivial characters of the cyclic
   group of order seven.

Every statement is quantified over all seven lines. Nothing here
distinguishes one line from another. The module makes no physical claim.

The finite statements are proved by `decide`. The polynomial statements
are proved by `linear_combination` against explicit cofactors. Nothing
is delegated to compiled evaluation.

The realization over the complex numbers is in
`FanoDifferenceSetComplex`.
-/

namespace FanoDifferenceSet


/-
## The base block and its translates
-/

/--
The line at `0` is the base block `{0, 1, 3}`.
-/
theorem baseBlock :
    Fano.line 0 = {0, 1, 3} := by
  decide


/--
Every cyclic line is the translate of the base block by its index.
-/
theorem line_eq_translate :
    ∀ i : Fano.Point,
      Fano.line i =
        (Fano.line 0).image (fun x => x + i) := by
  decide


/-
## The difference-set property
-/

/--
The ordered pairs of points of the line at `i` whose difference is `g`.
-/
def differencePairs
    (i g : Fano.Point) :
    Finset (Fano.Point × Fano.Point) :=
  (Fano.line i ×ˢ Fano.line i).filter
    (fun pair => pair.1 - pair.2 = g)


/--
The number of ordered pairs of points of the line at `i` whose
difference is `g`.
-/
def differenceCount
    (i g : Fano.Point) :
    ℕ :=
  (differencePairs i g).card


/--
The difference `0` occurs three times on every line, once for each
point. This is `k = 3`.
-/
theorem differenceCount_zero :
    ∀ i : Fano.Point,
      differenceCount i 0 = 3 := by
  decide


/--
Every nonzero residue modulo seven occurs exactly once as a difference
of two points of every line. This is `lambda = 1`.
-/
theorem differenceCount_of_ne_zero :
    ∀ i g : Fano.Point,
      g ≠ 0 →
        differenceCount i g = 1 := by
  decide


/--
Each of the seven cyclic Fano lines is a `(7, 3, 1)` planar difference
set in the cyclic group of order seven.
-/
theorem fano_lines_are_planar_difference_sets :
    (∀ i : Fano.Point, (Fano.line i).card = 3) ∧
    (∀ i : Fano.Point, differenceCount i 0 = 3) ∧
    (∀ i g : Fano.Point, g ≠ 0 → differenceCount i g = 1) :=
  ⟨Fano.line_card, differenceCount_zero, differenceCount_of_ne_zero⟩


/-
## Point values as natural numbers
-/

/--
The natural-number value of `i + 1`.
-/
theorem val_add_one :
    ∀ i : Fano.Point,
      (i + 1).val = (i.val + 1) % 7 := by
  decide


/--
The natural-number value of `i + 3`.
-/
theorem val_add_three :
    ∀ i : Fano.Point,
      (i + 3).val = (i.val + 3) % 7 := by
  decide


/--
The first point of a line is not among the other two.
-/
theorem first_notMem :
    ∀ i : Fano.Point,
      i ∉ ({i + 1, i + 3} : Finset Fano.Point) := by
  decide


/--
The second point of a line is not the third.
-/
theorem second_notMem :
    ∀ i : Fano.Point,
      i + 1 ∉ ({i + 3} : Finset Fano.Point) := by
  decide


section Spectral

variable {R : Type*} [CommRing R]

/-
## Roots of the seventh cyclotomic polynomial
-/

/--
`ζ` is a root of the seventh cyclotomic polynomial

    1 + x + x^2 + x^3 + x^4 + x^5 + x^6.
-/
def IsSeventhCyclotomicRoot
    (ζ : R) :
    Prop :=
  1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0


/--
A root of the seventh cyclotomic polynomial is a seventh root of unity.
-/
theorem pow_seven_eq_one
    {ζ : R}
    (h : IsSeventhCyclotomicRoot ζ) :
    ζ ^ 7 = 1 := by
  have h' : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := h
  linear_combination (ζ - 1) * h'


/--
Exponents of such a root may be reduced modulo seven.
-/
theorem pow_mod_seven
    {ζ : R}
    (h : IsSeventhCyclotomicRoot ζ)
    (n : ℕ) :
    ζ ^ (n % 7) = ζ ^ n :=
  (pow_eq_pow_mod n (pow_seven_eq_one h)).symm


/--
The first power of a root is a root.
-/
theorem root_pow_one
    {ζ : R}
    (h : IsSeventhCyclotomicRoot ζ) :
    IsSeventhCyclotomicRoot (ζ ^ 1) := by
  have h' : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := h
  show 1 + ζ ^ 1 + (ζ ^ 1) ^ 2 + (ζ ^ 1) ^ 3 + (ζ ^ 1) ^ 4
      + (ζ ^ 1) ^ 5 + (ζ ^ 1) ^ 6 = 0
  linear_combination h'


/--
The square of a root is a root.
-/
theorem root_pow_two
    {ζ : R}
    (h : IsSeventhCyclotomicRoot ζ) :
    IsSeventhCyclotomicRoot (ζ ^ 2) := by
  have h' : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := h
  show 1 + ζ ^ 2 + (ζ ^ 2) ^ 2 + (ζ ^ 2) ^ 3 + (ζ ^ 2) ^ 4
      + (ζ ^ 2) ^ 5 + (ζ ^ 2) ^ 6 = 0
  linear_combination
    (1 - ζ + ζ ^ 2 - ζ ^ 3 + ζ ^ 4 - ζ ^ 5 + ζ ^ 6) * h'


/--
The cube of a root is a root.
-/
theorem root_pow_three
    {ζ : R}
    (h : IsSeventhCyclotomicRoot ζ) :
    IsSeventhCyclotomicRoot (ζ ^ 3) := by
  have h' : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := h
  show 1 + ζ ^ 3 + (ζ ^ 3) ^ 2 + (ζ ^ 3) ^ 3 + (ζ ^ 3) ^ 4
      + (ζ ^ 3) ^ 5 + (ζ ^ 3) ^ 6 = 0
  linear_combination
    (1 - ζ + ζ ^ 3 - ζ ^ 4 + ζ ^ 6 - ζ ^ 8 + ζ ^ 9 - ζ ^ 11
      + ζ ^ 12) * h'


/--
The fourth power of a root is a root.
-/
theorem root_pow_four
    {ζ : R}
    (h : IsSeventhCyclotomicRoot ζ) :
    IsSeventhCyclotomicRoot (ζ ^ 4) := by
  have h' : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := h
  show 1 + ζ ^ 4 + (ζ ^ 4) ^ 2 + (ζ ^ 4) ^ 3 + (ζ ^ 4) ^ 4
      + (ζ ^ 4) ^ 5 + (ζ ^ 4) ^ 6 = 0
  linear_combination
    (1 - ζ + ζ ^ 4 - ζ ^ 5 + ζ ^ 7 - ζ ^ 9 + ζ ^ 11 - ζ ^ 13
      + ζ ^ 14 - ζ ^ 17 + ζ ^ 18) * h'


/--
The fifth power of a root is a root.
-/
theorem root_pow_five
    {ζ : R}
    (h : IsSeventhCyclotomicRoot ζ) :
    IsSeventhCyclotomicRoot (ζ ^ 5) := by
  have h' : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := h
  show 1 + ζ ^ 5 + (ζ ^ 5) ^ 2 + (ζ ^ 5) ^ 3 + (ζ ^ 5) ^ 4
      + (ζ ^ 5) ^ 5 + (ζ ^ 5) ^ 6 = 0
  linear_combination
    (1 - ζ + ζ ^ 5 - ζ ^ 6 + ζ ^ 7 - ζ ^ 8 + ζ ^ 10 - ζ ^ 11
      + ζ ^ 12 - ζ ^ 13 + ζ ^ 14 - ζ ^ 16 + ζ ^ 17 - ζ ^ 18
      + ζ ^ 19 - ζ ^ 23 + ζ ^ 24) * h'


/--
The sixth power of a root is a root. It is the inverse root.
-/
theorem root_pow_six
    {ζ : R}
    (h : IsSeventhCyclotomicRoot ζ) :
    IsSeventhCyclotomicRoot (ζ ^ 6) := by
  have h' : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := h
  show 1 + ζ ^ 6 + (ζ ^ 6) ^ 2 + (ζ ^ 6) ^ 3 + (ζ ^ 6) ^ 4
      + (ζ ^ 6) ^ 5 + (ζ ^ 6) ^ 6 = 0
  linear_combination
    (1 - ζ + ζ ^ 6 - ζ ^ 8 + ζ ^ 12 - ζ ^ 15 + ζ ^ 18 - ζ ^ 22
      + ζ ^ 24 - ζ ^ 29 + ζ ^ 30) * h'


/--
If `ζ` is a root of the seventh cyclotomic polynomial then so is `ζ ^ r`
for `r = 1, ..., 6`. These are the values at `1` of the six nontrivial
characters of the cyclic group of order seven.
-/
theorem isSeventhCyclotomicRoot_pow
    {ζ : R}
    (h : IsSeventhCyclotomicRoot ζ)
    {r : ℕ}
    (hr0 : 0 < r)
    (hr7 : r < 7) :
    IsSeventhCyclotomicRoot (ζ ^ r) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
      r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by
    omega
  · exact root_pow_one h
  · exact root_pow_two h
  · exact root_pow_three h
  · exact root_pow_four h
  · exact root_pow_five h
  · exact root_pow_six h


/-
## The spectral identity
-/

/--
The spectral identity for the base block `{0, 1, 3}`:

    (1 + ξ + ξ^3) * (1 + ξ^(-1) + ξ^(-3)) = 2,

with `ξ^(-1)` written as `ξ^6`.
-/
theorem baseBlock_spectral
    {ξ : R}
    (h : IsSeventhCyclotomicRoot ξ) :
    (1 + ξ + ξ ^ 3) * (1 + ξ ^ 6 + (ξ ^ 6) ^ 3) = 2 := by
  have h' : 1 + ξ + ξ ^ 2 + ξ ^ 3 + ξ ^ 4 + ξ ^ 5 + ξ ^ 6 = 0 := h
  linear_combination
    (-1 + 2 * ξ - ξ ^ 2 + ξ ^ 3 - ξ ^ 4 + ξ ^ 6 - ξ ^ 7 + ξ ^ 8
      - ξ ^ 11 + ξ ^ 13 - ξ ^ 14 + ξ ^ 15) * h'


/--
The character sum of the line at `i`, for the character whose value at
`1` is `ξ`. The three terms are the three points `i`, `i + 1`, `i + 3`
of `Fano.line i`.
-/
def lineCharacterSum
    (ξ : R)
    (i : Fano.Point) :
    R :=
  ξ ^ i.val + ξ ^ (i + 1).val + ξ ^ (i + 3).val


/--
The character sum is the sum of `ξ ^ d` over the points `d` of
`Fano.line i`.
-/
theorem sum_line_eq_lineCharacterSum
    (ξ : R)
    (i : Fano.Point) :
    ∑ d ∈ Fano.line i, ξ ^ d.val = lineCharacterSum ξ i := by
  unfold lineCharacterSum Fano.line
  rw [Finset.sum_insert (first_notMem i),
    Finset.sum_insert (second_notMem i),
    Finset.sum_singleton]
  ring


/--
The trivial character sums to the block size `k = 3`.
-/
theorem lineCharacterSum_one
    (i : Fano.Point) :
    lineCharacterSum (1 : R) i = 3 := by
  unfold lineCharacterSum
  simp only [one_pow]
  norm_num


/--
The spectral identity for every cyclic Fano line.

For a root `ξ` of the seventh cyclotomic polynomial, the character sum
of the line at `i` times the character sum at the inverse root is
`2 = k - lambda`.
-/
theorem lineCharacterSum_mul_inverse
    {ξ : R}
    (h : IsSeventhCyclotomicRoot ξ)
    (i : Fano.Point) :
    lineCharacterSum ξ i * lineCharacterSum (ξ ^ 6) i = 2 := by
  have h6 : IsSeventhCyclotomicRoot (ξ ^ 6) := root_pow_six h
  have h7 : ξ ^ 7 = 1 := pow_seven_eq_one h
  have hbase : (1 + ξ + ξ ^ 3) * (1 + ξ ^ 6 + (ξ ^ 6) ^ 3) = 2 :=
    baseBlock_spectral h
  have hmul : ξ * ξ ^ 6 = ξ ^ 7 := by ring
  have hunit : ξ ^ i.val * (ξ ^ 6) ^ i.val = 1 := by
    rw [← mul_pow ξ (ξ ^ 6) i.val, hmul, h7, one_pow]
  unfold lineCharacterSum
  rw [val_add_one i, val_add_three i,
    pow_mod_seven h (i.val + 1), pow_mod_seven h (i.val + 3),
    pow_mod_seven h6 (i.val + 1), pow_mod_seven h6 (i.val + 3)]
  linear_combination
    (ξ ^ i.val * (ξ ^ 6) ^ i.val) * hbase + 2 * hunit


/--
The spectral identity for the six nontrivial characters.

If `ζ` is a root of the seventh cyclotomic polynomial, the character
with value `ζ ^ j` at `1`, for `j = 1, ..., 6`, has character sum of
squared modulus `2` on every cyclic Fano line.
-/
theorem nontrivial_character_spectral
    {ζ : R}
    (h : IsSeventhCyclotomicRoot ζ)
    {j : ℕ}
    (hj0 : 0 < j)
    (hj7 : j < 7)
    (i : Fano.Point) :
    lineCharacterSum (ζ ^ j) i *
        lineCharacterSum ((ζ ^ j) ^ 6) i = 2 :=
  lineCharacterSum_mul_inverse
    (isSeventhCyclotomicRoot_pow h hj0 hj7) i

end Spectral

end FanoDifferenceSet


#check FanoDifferenceSet.baseBlock
#check FanoDifferenceSet.line_eq_translate
#check FanoDifferenceSet.differenceCount_zero
#check FanoDifferenceSet.differenceCount_of_ne_zero
#check FanoDifferenceSet.fano_lines_are_planar_difference_sets
#check FanoDifferenceSet.isSeventhCyclotomicRoot_pow
#check FanoDifferenceSet.baseBlock_spectral
#check FanoDifferenceSet.sum_line_eq_lineCharacterSum
#check FanoDifferenceSet.lineCharacterSum_mul_inverse
#check FanoDifferenceSet.nontrivial_character_spectral
