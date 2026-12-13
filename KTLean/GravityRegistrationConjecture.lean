import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# The gravity registration conjecture

## Formal status

**Conjecture. It is stated as a predicate, never asserted. No axiom is
introduced.**

For a supplied dimensionless registration `mu` and number `alpha`, the
frozen conjectured formula is

    mu = exp (-pi (14 + 180 alpha^2)),

equivalently, when `mu >= 0`,

    mu^2 = exp (-2 pi (14 + 180 alpha^2)).

The papers apply `mu` to a mass divided by the Planck mass and `alpha`
to the fine-structure constant. This module supplies neither that
physical interpretation nor any measured magnitude.

## Provenance of the integers

The integers `14` and `180` were read from the measured pair coupling.
They are not derived in KTLean. Their proposed explanations remain open.
The formula is frozen as printed: changing either integer, the power of
`alpha`, or the factor of `pi` produces a different conjecture.

## Proved consequences of the formula

* the registration and squared-coupling forms are equivalent for a
  nonnegative registration;
* the conjectured registration and coupling are positive;
* both decrease strictly with `alpha` on the nonnegative half-line;
* a fractional change `eps` in `alpha` changes `log g` by exactly
  `S eps + (S / 2) eps^2`, with `S = -720 pi alpha^2`;
* a conditional state-count relation follows if its displayed closed
  form is separately assumed.

These are mathematical properties of the supplied formula, not a proof
of the conjecture or a derivation of any physical constant.
-/

namespace GravityRegistrationConjecture

/-
## The frozen formula
-/

/-- The conjectured exponent `14 + 180 alpha^2`. -/
noncomputable def exponent (α : ℝ) : ℝ :=
  14 + 180 * α ^ 2

/-- The conjectured registration `exp (-pi (14 + 180 alpha^2))`. -/
noncomputable def conjecturedRegistration (α : ℝ) : ℝ :=
  Real.exp (-(Real.pi * exponent α))

/-- The conjectured pair coupling `exp (-2 pi (14 + 180 alpha^2))`. -/
noncomputable def conjecturedPairCoupling (α : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * exponent α))

/-- The conjecture for a supplied dimensionless registration `μ` and a
value of `alpha`. This predicate is defined but never asserted. Any
interpretation of `μ` as a mass ratio is additional input. -/
def Holds (μ α : ℝ) : Prop :=
  μ = conjecturedRegistration α

theorem conjecturedRegistration_positive (α : ℝ) :
    0 < conjecturedRegistration α := by
  unfold conjecturedRegistration
  exact Real.exp_pos _

theorem conjecturedPairCoupling_positive (α : ℝ) :
    0 < conjecturedPairCoupling α := by
  unfold conjecturedPairCoupling
  exact Real.exp_pos _

/-- The conjectured pair coupling is the square of the conjectured
registration. -/
theorem conjecturedPairCoupling_eq_sq (α : ℝ) :
    conjecturedPairCoupling α = conjecturedRegistration α ^ 2 := by
  unfold conjecturedPairCoupling conjecturedRegistration
  rw [show -(2 * Real.pi * exponent α) =
      -(Real.pi * exponent α) + -(Real.pi * exponent α) by ring,
    Real.exp_add, pow_two]

theorem log_conjecturedRegistration (α : ℝ) :
    Real.log (conjecturedRegistration α) = -(Real.pi * exponent α) := by
  unfold conjecturedRegistration
  exact Real.log_exp _

theorem log_conjecturedPairCoupling (α : ℝ) :
    Real.log (conjecturedPairCoupling α) =
      -(2 * Real.pi * exponent α) := by
  unfold conjecturedPairCoupling
  exact Real.log_exp _

/-
## Equivalence of the two printed forms
-/

/-- A registration satisfying the conjecture has the stated square. -/
theorem pairCoupling_of_holds (μ α : ℝ) (h : Holds μ α) :
    μ ^ 2 = conjecturedPairCoupling α := by
  change μ = conjecturedRegistration α at h
  rw [h, conjecturedPairCoupling_eq_sq]

/-- For a nonnegative supplied registration, the registration and
squared-coupling forms of the conjecture are equivalent. -/
theorem holds_iff_pairCoupling (μ α : ℝ) (hμ : 0 ≤ μ) :
    Holds μ α ↔ μ ^ 2 = conjecturedPairCoupling α := by
  constructor
  · exact pairCoupling_of_holds μ α
  · intro h
    have hsq : μ ^ 2 = conjecturedRegistration α ^ 2 := by
      rw [← conjecturedPairCoupling_eq_sq α]
      exact h
    exact
      (sq_eq_sq₀ hμ (le_of_lt (conjecturedRegistration_positive α))).mp hsq

/-
## Dependence on alpha
-/

/-- The exponent is strictly increasing in `alpha` for `alpha >= 0`. -/
theorem exponent_lt {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h : α₁ < α₂) :
    exponent α₁ < exponent α₂ := by
  have hd : 0 < α₂ - α₁ := by linarith
  have hs : 0 < α₁ + α₂ := by linarith
  have hp : 0 < (α₂ - α₁) * (α₁ + α₂) := mul_pos hd hs
  unfold exponent
  nlinarith [hp]

/-- The conjectured registration is strictly decreasing in `alpha` for
`alpha >= 0`. -/
theorem conjecturedRegistration_lt {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁)
    (h : α₁ < α₂) :
    conjecturedRegistration α₂ < conjecturedRegistration α₁ := by
  have he : exponent α₁ < exponent α₂ := exponent_lt h₁ h
  have hd : 0 < exponent α₂ - exponent α₁ := by linarith
  have hp : 0 < Real.pi * (exponent α₂ - exponent α₁) :=
    mul_pos Real.pi_pos hd
  unfold conjecturedRegistration
  apply Real.exp_lt_exp.mpr
  nlinarith [hp]

/-- The conjectured pair coupling is strictly decreasing in `alpha` for
`alpha >= 0`. -/
theorem conjecturedPairCoupling_lt {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁)
    (h : α₁ < α₂) :
    conjecturedPairCoupling α₂ < conjecturedPairCoupling α₁ := by
  have he : exponent α₁ < exponent α₂ := exponent_lt h₁ h
  have hd : 0 < exponent α₂ - exponent α₁ := by linarith
  have hp : 0 < Real.pi * (exponent α₂ - exponent α₁) :=
    mul_pos Real.pi_pos hd
  unfold conjecturedPairCoupling
  apply Real.exp_lt_exp.mpr
  nlinarith [hp]

/-- The logarithmic sensitivity of the conjectured pair coupling to
`alpha`: `S = -720 pi alpha^2`. -/
noncomputable def logSensitivity (α : ℝ) : ℝ :=
  -(720 * Real.pi * α ^ 2)

/-- An additive change `delta` in `alpha` changes `log g` by exactly
`-720 pi alpha delta - 360 pi delta^2`. -/
theorem log_conjecturedPairCoupling_shift (α δ : ℝ) :
    Real.log (conjecturedPairCoupling (α + δ)) -
        Real.log (conjecturedPairCoupling α) =
      -(720 * Real.pi * α) * δ - 360 * Real.pi * δ ^ 2 := by
  rw [log_conjecturedPairCoupling (α + δ), log_conjecturedPairCoupling α]
  unfold exponent
  ring

/-- A fractional change `eps` in `alpha` changes `log g` by exactly
`S eps + (S / 2) eps^2`. The first-order coefficient is the logarithmic
derivative `d log g / d log alpha = -720 pi alpha^2`. -/
theorem log_conjecturedPairCoupling_scale (α ε : ℝ) :
    Real.log (conjecturedPairCoupling (α * (1 + ε))) -
        Real.log (conjecturedPairCoupling α) =
      logSensitivity α * ε + logSensitivity α / 2 * ε ^ 2 := by
  rw [log_conjecturedPairCoupling (α * (1 + ε)),
    log_conjecturedPairCoupling α]
  unfold exponent logSensitivity
  ring

/-
## A conditional relation to a state count

The papers record a closed form `log n = 14 pi^2 + log 8` for a
cosmological state count. KTLean selects no state count, and this
module asserts neither that closed form nor the conjecture. The theorem
records only that the two share the integer `14`: under the closed
form, `log n` is the stated function of the conjectured coupling.
-/

theorem stateCount_relation (α n : ℝ)
    (hn : Real.log n = 14 * Real.pi ^ 2 + Real.log 8) :
    Real.log n =
      Real.log 8 -
          Real.pi / 2 * Real.log (conjecturedPairCoupling α) -
        180 * Real.pi ^ 2 * α ^ 2 := by
  rw [hn, log_conjecturedPairCoupling α]
  unfold exponent
  ring

end GravityRegistrationConjecture

#check GravityRegistrationConjecture.Holds
#check GravityRegistrationConjecture.holds_iff_pairCoupling
#check GravityRegistrationConjecture.conjecturedPairCoupling_lt
#check GravityRegistrationConjecture.log_conjecturedPairCoupling_scale
#check GravityRegistrationConjecture.stateCount_relation
