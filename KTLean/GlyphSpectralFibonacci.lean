import KTLean.GlyphSpectralTriadicEngine
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# The Positive Fixed Point of the Additive Ratio Update

## Scope

For the specified real map

    ratioUpdate r = 1 + 1 / r,

this module proves that the unique positive fixed point is
`phi = (1 + Real.sqrt 5) / 2`. The proof reduces the fixed-point
equation to `r² = r + 1` and proves uniqueness among positive roots.
It also proves `phi⁻¹ = phi - 1` and the reciprocal identity.

The additive closure law is explicitly chosen as `x + y`; its unique
completion theorem is the generic uniqueness of a function's output.
The fixed-point results concern this chosen update map. They do not
assert convergence of Fibonacci quotients or assign values to glyphs.
-/

namespace GlyphSpectralFibonacci

open GlyphSpectralTriadicEngine

/--
The chosen additive closure law.
-/
def additiveClosure :
    ClosureLaw ℝ :=
  fun x y =>
    x + y

/--
The additive closure has one unique completion for every ordered pair.
-/
theorem additiveClosure_unique
    (x y : ℝ) :
    ∃! z : ℝ,
      Completes
        additiveClosure
        x
        y
        z := by

  exact
    existsUnique_completion
      additiveClosure
      x
      y

/--
The ratio update induced by additive closure.

For nonzero `x` and `y` with `y / x = r`, the next ratio is

    (x + y) / y = 1 + 1 / r.
-/
noncomputable def ratioUpdate
    (r : ℝ) :
    ℝ :=
  1 + 1 / r

/--
A positive fixed point of the specified ratio update.
-/
def IsPositiveStableRatio
    (r : ℝ) :
    Prop :=

  0 < r
    ∧
  ratioUpdate r =
    r

/--
Every positive stable ratio satisfies the golden quadratic.
-/
theorem stableRatio_quadratic
    {r : ℝ}
    (hStable :
      IsPositiveStableRatio r) :
    r ^ 2 =
      r + 1 := by

  rcases hStable with
    ⟨hPositive, hFixed⟩

  have hNonzero :
      r ≠ 0 :=
    ne_of_gt hPositive

  unfold ratioUpdate at hFixed

  field_simp [hNonzero] at hFixed

  nlinarith

/--
The real golden ratio.
-/
noncomputable def phi :
    ℝ :=
  (
    1 + Real.sqrt 5
  ) / 2

/--
The square of `sqrt 5` is `5`.
-/
theorem sqrt_five_squared :
    (Real.sqrt 5) ^ 2 =
      5 := by

  exact
    Real.sq_sqrt
      (
        by
          norm_num
      )

/--
The golden ratio satisfies its defining quadratic.
-/
theorem phi_quadratic :
    phi ^ 2 =
      phi + 1 := by

  unfold phi

  have hSquare :
      (Real.sqrt 5) ^ 2 =
        5 :=
    sqrt_five_squared

  nlinarith

/--
The golden ratio is positive.
-/
theorem phi_positive :
    0 < phi := by

  unfold phi

  have hSqrtNonnegative :
      0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5

  nlinarith

/--
The golden ratio is nonzero.
-/
theorem phi_ne_zero :
    phi ≠ 0 := by

  exact
    ne_of_gt
      phi_positive

/--
The golden ratio is a fixed point of the additive ratio update.
-/
theorem ratioUpdate_phi :
    ratioUpdate phi =
      phi := by

  unfold ratioUpdate

  field_simp [phi_ne_zero]

  nlinarith [
    phi_quadratic
  ]

/--
The golden ratio is a positive stable ratio.
-/
theorem phi_isPositiveStableRatio :
    IsPositiveStableRatio phi := by

  exact
    ⟨
      phi_positive,
      ratioUpdate_phi
    ⟩

/--
Two positive roots of the golden quadratic are equal.
-/
theorem positive_golden_root_unique
    {left right : ℝ}
    (hLeftPositive :
      0 < left)
    (hRightPositive :
      0 < right)
    (hLeft :
      left ^ 2 =
        left + 1)
    (hRight :
      right ^ 2 =
        right + 1) :
    left =
      right := by

  have hFactor :
      (
        left - right
      )
        *
      (
        left + right - 1
      ) =
        0 := by

    nlinarith

  rcases
    mul_eq_zero.mp hFactor
  with
    hEqual | hSum

  · exact
      sub_eq_zero.mp
        hEqual

  · exfalso

    nlinarith

/--
The golden ratio is the unique positive fixed point of the specified
ratio update.
-/
theorem existsUnique_positiveStableRatio :
    ∃! r : ℝ,
      IsPositiveStableRatio r := by

  refine
    ⟨
      phi,
      phi_isPositiveStableRatio,
      ?_
    ⟩

  intro other hOther

  exact
    positive_golden_root_unique
      hOther.1
      phi_positive
      (
        stableRatio_quadratic
          hOther
      )
      phi_quadratic

/--
The reciprocal golden ratio.
-/
noncomputable def inversePhi :
    ℝ :=
  phi⁻¹

/--
The reciprocal golden ratio is positive.
-/
theorem inversePhi_positive :
    0 < inversePhi := by

  unfold inversePhi

  exact
    inv_pos.mpr
      phi_positive

/--
The reciprocal golden ratio equals `φ - 1`.
-/
theorem inversePhi_eq_phi_sub_one :
    inversePhi =
      phi - 1 := by

  unfold inversePhi

  field_simp [phi_ne_zero]

  nlinarith [
    phi_quadratic
  ]

/--
The golden ratio and its reciprocal multiply to one.
-/
theorem inversePhi_mul_phi :
    inversePhi * phi =
      1 := by

  unfold inversePhi

  exact
    inv_mul_cancel₀
      phi_ne_zero

end GlyphSpectralFibonacci

#check GlyphSpectralFibonacci.additiveClosure
#check GlyphSpectralFibonacci.additiveClosure_unique
#check GlyphSpectralFibonacci.ratioUpdate
#check GlyphSpectralFibonacci.IsPositiveStableRatio
#check GlyphSpectralFibonacci.stableRatio_quadratic
#check GlyphSpectralFibonacci.phi
#check GlyphSpectralFibonacci.phi_quadratic
#check GlyphSpectralFibonacci.phi_positive
#check GlyphSpectralFibonacci.ratioUpdate_phi
#check GlyphSpectralFibonacci.phi_isPositiveStableRatio
#check GlyphSpectralFibonacci.positive_golden_root_unique
#check GlyphSpectralFibonacci.existsUnique_positiveStableRatio
#check GlyphSpectralFibonacci.inversePhi
#check GlyphSpectralFibonacci.inversePhi_eq_phi_sub_one
#check GlyphSpectralFibonacci.inversePhi_mul_phi
