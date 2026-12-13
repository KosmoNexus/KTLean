import Mathlib.Tactic

/-!
# Rational Wallis Factors and Finite Products

## Scope

The three readouts are defined to be the consecutive integers

    2n + 1, 2n + 2, 2n + 3.

This module proves the algebraic identity

    (2n + 2)² / ((2n + 1)(2n + 3))
      = 4(n + 1)² / (4(n + 1)² - 1)

over the rationals. It defines the finite products of these Wallis
factors and proves their recurrence and positivity. The readouts and
product recurrence are chosen definitions.

`GlyphSpectralWallisLimit` identifies the real casts of these finite
products with Mathlib's Wallis products and derives their limit.
-/

namespace GlyphSpectralWallisKernel

/--
The lower member of the stage-`n` consecutive triple.
-/
def lowerReadout
    (n : Nat) :
    Nat :=
  2 * n + 1

/--
The central member of the stage-`n` consecutive triple.
-/
def centralReadout
    (n : Nat) :
    Nat :=
  2 * n + 2

/--
The upper member of the stage-`n` consecutive triple.
-/
def upperReadout
    (n : Nat) :
    Nat :=
  2 * n + 3

/--
The three readouts are consecutive.
-/
theorem readout_triad_consecutive
    (n : Nat) :
    centralReadout n =
        lowerReadout n + 1
      ∧
    upperReadout n =
        centralReadout n + 1 := by

  constructor <;>
    simp [
      lowerReadout,
      centralReadout,
      upperReadout
    ]

/--
The rational observable formed from the consecutive triple.
-/
def wallisObservable
    (n : Nat) :
    ℚ :=

  (
    centralReadout n : ℚ
  ) ^ 2
    /
  (
    (
      lowerReadout n : ℚ
    )
      *
    (
      upperReadout n : ℚ
    )
  )

/--
The standard stage-`n` Wallis factor, indexed from zero.
-/
def wallisFactor
    (n : Nat) :
    ℚ :=

  4 * ((n + 1 : Nat) : ℚ) ^ 2
    /
  (
    4 * ((n + 1 : Nat) : ℚ) ^ 2 - 1
  )

/--
The lower readout is nonzero.
-/
theorem lowerReadout_ne_zero
    (n : Nat) :
    (lowerReadout n : ℚ) ≠ 0 := by

  unfold lowerReadout

  have hn :
      (0 : ℚ) ≤ (n : ℚ) := by
    positivity

  push_cast

  nlinarith

/--
The denominator of the Wallis factor is nonzero.
-/
theorem wallisFactor_denominator_ne_zero
    (n : Nat) :
    4 * ((n + 1 : Nat) : ℚ) ^ 2 - 1 ≠
      0 := by

  have h :
      (1 : ℚ) ≤
        ((n + 1 : Nat) : ℚ) := by

    exact_mod_cast
      Nat.succ_le_succ
        (Nat.zero_le n)

  nlinarith [
    sq_nonneg
      (((n + 1 : Nat) : ℚ) - 1)
  ]

/--
The observable of the consecutive triple is exactly the Wallis factor.
-/
theorem wallisObservable_eq_factor
    (n : Nat) :
    wallisObservable n =
      wallisFactor n := by

  unfold wallisObservable
  unfold wallisFactor
  unfold lowerReadout
  unfold centralReadout
  unfold upperReadout

  push_cast

  have hNumerator :
      (2 * (n : ℚ) + 2) ^ 2 =
        4 * ((n : ℚ) + 1) ^ 2 := by

    ring

  have hDenominator :
      (2 * (n : ℚ) + 1)
          *
        (2 * (n : ℚ) + 3) =
      4 * ((n : ℚ) + 1) ^ 2 - 1 := by

    ring

  rw [
    hNumerator,
    hDenominator
  ]

/--
Every Wallis factor is positive.
-/
theorem wallisFactor_positive
    (n : Nat) :
    0 <
      wallisFactor n := by

  unfold wallisFactor

  have hN :
      (1 : ℚ) ≤
        ((n + 1 : Nat) : ℚ) := by

    exact_mod_cast
      Nat.succ_le_succ
        (Nat.zero_le n)

  apply div_pos

  · positivity

  · nlinarith

/--
Finite multiplicative accumulation of the Wallis stream.
-/
def wallisProduct :
    Nat →
      ℚ

  | 0 =>
      1

  | n + 1 =>
      wallisProduct n *
        wallisFactor n

/--
The empty Wallis product is one.
-/
@[simp]
theorem wallisProduct_zero :
    wallisProduct 0 =
      1 := by

  rfl

/--
Each successor product multiplies the previous product by the next
Wallis factor.
-/
@[simp]
theorem wallisProduct_succ
    (n : Nat) :
    wallisProduct (n + 1) =
      wallisProduct n *
        wallisFactor n := by

  rfl

/--
The finite product remains positive at every depth.
-/
theorem wallisProduct_positive
    (n : Nat) :
    0 <
      wallisProduct n := by

  induction n with

  | zero =>
      norm_num

  | succ n ih =>
      rw [
        wallisProduct_succ
      ]

      exact
        mul_pos
          ih
          (wallisFactor_positive n)

end GlyphSpectralWallisKernel

#check GlyphSpectralWallisKernel.lowerReadout
#check GlyphSpectralWallisKernel.centralReadout
#check GlyphSpectralWallisKernel.upperReadout
#check GlyphSpectralWallisKernel.readout_triad_consecutive
#check GlyphSpectralWallisKernel.wallisObservable
#check GlyphSpectralWallisKernel.wallisFactor
#check GlyphSpectralWallisKernel.wallisObservable_eq_factor
#check GlyphSpectralWallisKernel.wallisFactor_positive
#check GlyphSpectralWallisKernel.wallisProduct
#check GlyphSpectralWallisKernel.wallisProduct_positive
