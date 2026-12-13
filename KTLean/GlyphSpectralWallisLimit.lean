import KTLean.GlyphSpectralWallisDefect
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Tactic

/-!
# The Rational Wallis Products Converge to π / 2

## Scope

This module proves that the real cast of the rational Wallis factor
and finite product agrees at each index with Mathlib's corresponding
factor and `Real.Wallis.W` product.

The local contribution is the exact pointwise identification, including
cast and denominator calculations. The analytic convergence theorem is
Mathlib's `Real.Wallis.tendsto_W_nhds_pi_div_two`, transported through
that identification. Consequently, the real products converge to
`Real.pi / 2`, and twice the products converge to `Real.pi`.

The final reciprocal identity follows from positivity of `Real.pi`.
-/

namespace GlyphSpectralWallisLimit

open Filter
open Finset
open scoped Topology

open GlyphSpectralWallisKernel

/--
The real-valued form of the defined rational Wallis factor.
-/
noncomputable def realWallisFactor
    (n : Nat) :
    ℝ :=

  (wallisFactor n : ℝ)

/--
The factor used by Mathlib's Wallis product.
-/
noncomputable def mathlibWallisFactor
    (n : Nat) :
    ℝ :=

  ((2 : ℝ) * n + 2) / (2 * n + 1)
    *
  ((2 : ℝ) * n + 2) / (2 * n + 3)

/--
The denominator `2n + 1` is positive over the reals.
-/
theorem lower_real_positive
    (n : Nat) :
    0 <
      (2 : ℝ) * n + 1 := by

  positivity

/--
The denominator `2n + 3` is positive over the reals.
-/
theorem upper_real_positive
    (n : Nat) :
    0 <
      (2 : ℝ) * n + 3 := by

  positivity

/--
The denominator `4(n+1)² - 1` is positive over the reals.
-/
theorem wallis_real_denominator_positive
    (n : Nat) :
    0 <
      4 * ((n : ℝ) + 1) ^ 2 - 1 := by

  have hn :
      0 ≤ (n : ℝ) := by
    positivity

  nlinarith [
    sq_nonneg ((n : ℝ) + 1)
  ]

/--
The real cast of the rational factor is exactly Mathlib's Wallis factor.
-/
theorem realWallisFactor_eq_mathlib
    (n : Nat) :
    realWallisFactor n =
      mathlibWallisFactor n := by

  unfold realWallisFactor
  unfold wallisFactor
  unfold mathlibWallisFactor

  push_cast

  have hLower :
      (2 : ℝ) * n + 1 ≠ 0 :=
    ne_of_gt
      (lower_real_positive n)

  have hUpper :
      (2 : ℝ) * n + 3 ≠ 0 :=
    ne_of_gt
      (upper_real_positive n)

  have hCentral :
      4 * ((n : ℝ) + 1) ^ 2 - 1 ≠ 0 :=
    ne_of_gt
      (wallis_real_denominator_positive n)

  field_simp [
    hLower,
    hUpper,
    hCentral
  ]

  ring

/--
The real cast of the defined finite rational product.
-/
noncomputable def realWallisProduct
    (n : Nat) :
    ℝ :=

  (wallisProduct n : ℝ)

/--
The real finite product obeys the same successor recurrence.
-/
@[simp]
theorem realWallisProduct_zero :
    realWallisProduct 0 =
      1 := by

  simp [
    realWallisProduct
  ]

@[simp]
theorem realWallisProduct_succ
    (n : Nat) :
    realWallisProduct (n + 1) =
      realWallisProduct n *
        realWallisFactor n := by

  unfold realWallisProduct
  unfold realWallisFactor

  rw [
    wallisProduct_succ
  ]

  norm_cast

/--
The cast rational product equals Mathlib's finite Wallis product at
every index.
-/
theorem realWallisProduct_eq_mathlib_W
    (n : Nat) :
    realWallisProduct n =
      Real.Wallis.W n := by

  induction n with

  | zero =>
      simp [
        realWallisProduct,
        Real.Wallis.W
      ]

   | succ n ih =>
      rw [
        realWallisProduct_succ,
        Real.Wallis.W_succ,
        ih,
        realWallisFactor_eq_mathlib
      ]

      unfold mathlibWallisFactor

      simp only [
        div_eq_mul_inv
      ]

      ring

/--
The real cast of the rational Wallis product converges to `π / 2`.
-/
theorem tendsto_realWallisProduct_pi_div_two :
    Tendsto
        realWallisProduct
        atTop
        (𝓝 (Real.pi / 2)) := by

  have hWallis :
      Tendsto
        Real.Wallis.W
        atTop
        (𝓝 (Real.pi / 2)) :=
    Real.Wallis.tendsto_W_nhds_pi_div_two

  apply
    hWallis.congr'

  filter_upwards with n

  symm

  exact
    realWallisProduct_eq_mathlib_W n

/--
Doubling the real casts of the finite Wallis products converges to π.
-/
theorem tendsto_two_mul_realWallisProduct_pi :
    Tendsto
        (fun n =>
          2 * realWallisProduct n)
        atTop
        (𝓝 Real.pi) := by

  have hTwo :
      Tendsto
        (fun _ : Nat => (2 : ℝ))
        atTop
        (𝓝 2) :=
    tendsto_const_nhds

  have hProduct :
      Tendsto
        (fun n =>
          2 * realWallisProduct n)
        atTop
        (𝓝 (2 * (Real.pi / 2))) :=
    hTwo.mul
      tendsto_realWallisProduct_pi_div_two

  convert hProduct using 1;
    ring_nf

/--
The circle constant π is nonzero.
-/
theorem pi_ne_zero :
    Real.pi ≠ 0 := by

  exact
    ne_of_gt
      Real.pi_pos

/--
The circle constant and its inverse form a reciprocal pair.
-/
theorem inverse_pi_mul_pi :
    Real.pi⁻¹ * Real.pi =
      1 := by

  exact
    inv_mul_cancel₀
      pi_ne_zero

end GlyphSpectralWallisLimit

#check GlyphSpectralWallisLimit.realWallisFactor
#check GlyphSpectralWallisLimit.mathlibWallisFactor
#check GlyphSpectralWallisLimit.realWallisFactor_eq_mathlib
#check GlyphSpectralWallisLimit.realWallisProduct
#check GlyphSpectralWallisLimit.realWallisProduct_eq_mathlib_W
#check GlyphSpectralWallisLimit.tendsto_realWallisProduct_pi_div_two
#check GlyphSpectralWallisLimit.tendsto_two_mul_realWallisProduct_pi
#check GlyphSpectralWallisLimit.inverse_pi_mul_pi
