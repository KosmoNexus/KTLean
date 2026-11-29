import KTLean.PhysicalMassRegistration
import KTLean.GlyphSpectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# The gravity registration conjecture

## Formal status

**Conjecture. It is stated here as a definition. This module does not
assert it, and no axiom is introduced.**

## Developmental predecessor

`PhysicalMassRegistration`

The preceding module proves that a positive mass scale `m` has a
registration `mu = m / mP`, that its pair coupling is `g = mu^2`, and
that `G` is fixed by `mu` through `G m^2 = mu^2 hbar c`. It says nothing
about the value of `mu`.

The conjecture is a statement about that value. For a mass scale and a
dimensionless number `alpha`,

    mu = exp (-pi (14 + 180 alpha^2)),

equivalently

    g  = exp (-2 pi (14 + 180 alpha^2)).

The papers apply it to the proton, with `alpha` the fine-structure
constant. This module names no particle and inserts no magnitude.

## Provenance of the integers

The integers `14` and `180` were read from the measured value of the
pair coupling. They are not derived in KTLean. Neither is an entry of
the registered glyph spectrum, which is proved below as
`exponent_integers_not_registered`. The accounts of them given in the
papers are all open.

The formula is frozen as printed. A change to either integer, to the
power of `alpha`, or to the factor of `pi` is a different conjecture and
is to be recorded as one.

## Contents

* the two printed forms are equivalent;
* if the conjecture holds, `G = exp (-2 pi (14 + 180 alpha^2)) hbar c / m^2`;
* the conjectured coupling is strictly decreasing in `alpha` for
  `alpha >= 0`;
* a fractional change `eps` in `alpha` changes `log g` by exactly
  `S eps + (S / 2) eps^2` with `S = -720 pi alpha^2`;
* a conditional relation between the exponent and a closed form for a
  state count, recorded without asserting either.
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

/-- The conjecture for a mass scale and a value of `alpha`: the
registration of the mass scale equals the conjectured registration.
This is a definition. Nothing in KTLean asserts it. -/
def Holds (planck : PhysicalPlanckScale.Normalization)
    (n : PhysicalMassRegistration.Normalization) (α : ℝ) : Prop :=
  PhysicalMassRegistration.registration planck n =
    conjecturedRegistration α

/-- Neither integer of the exponent is an entry of the registered glyph
spectrum. -/
theorem exponent_integers_not_registered :
    GlyphSpectrum.SpectralValue.natural 14 ∉ GlyphSpectrum.values ∧
    GlyphSpectrum.SpectralValue.natural 180 ∉ GlyphSpectrum.values := by
  decide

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
## Consequences of the conjecture
-/

/-- If the conjecture holds, the pair coupling is the conjectured pair
coupling. -/
theorem pairCoupling_of_holds
    (planck : PhysicalPlanckScale.Normalization)
    (n : PhysicalMassRegistration.Normalization) (α : ℝ)
    (h : Holds planck n α) :
    PhysicalMassRegistration.pairCoupling planck n =
      conjecturedPairCoupling α := by
  have h' :
      PhysicalMassRegistration.registration planck n =
        conjecturedRegistration α := h
  rw [PhysicalMassRegistration.pairCoupling_eq_registration_sq planck n,
    conjecturedPairCoupling_eq_sq α, h']

/-- The two printed forms of the conjecture are equivalent: it holds for
the registration exactly when it holds for the pair coupling. -/
theorem holds_iff_pairCoupling
    (planck : PhysicalPlanckScale.Normalization)
    (n : PhysicalMassRegistration.Normalization) (α : ℝ) :
    Holds planck n α ↔
      PhysicalMassRegistration.pairCoupling planck n =
        conjecturedPairCoupling α := by
  constructor
  · intro h
    exact pairCoupling_of_holds planck n α h
  · intro h
    have hsq :
        PhysicalMassRegistration.registration planck n ^ 2 =
          conjecturedRegistration α ^ 2 := by
      rw [← PhysicalMassRegistration.pairCoupling_eq_registration_sq
          planck n,
        ← conjecturedPairCoupling_eq_sq α]
      exact h
    exact
      (sq_eq_sq₀
        (le_of_lt
          (PhysicalMassRegistration.registration_positive planck n))
        (le_of_lt (conjecturedRegistration_positive α))).mp hsq

/-- If the conjecture holds, the gravitational coupling is fixed by
`alpha` in the units carried by `hbar`, `c` and the mass scale. -/
theorem gravityCoupling_of_holds
    (planck : PhysicalPlanckScale.Normalization)
    (n : PhysicalMassRegistration.Normalization) (α : ℝ)
    (h : Holds planck n α) :
    PhysicalPlanckScale.gravityCoupling planck =
      conjecturedPairCoupling α *
          (PhysicalPlanckScale.hbar planck *
            PhysicalPlanckScale.causalSpeed planck) /
        n.massScale ^ 2 := by
  have h' :
      PhysicalMassRegistration.registration planck n =
        conjecturedRegistration α := h
  rw [conjecturedPairCoupling_eq_sq α, ← h']
  exact PhysicalMassRegistration.gravityCoupling_eq planck n

/-- The consequences with the formula written out as printed. -/
theorem consequences_of_holds
    (planck : PhysicalPlanckScale.Normalization)
    (n : PhysicalMassRegistration.Normalization) (α : ℝ)
    (h : Holds planck n α) :
    PhysicalMassRegistration.pairCoupling planck n =
        Real.exp (-(2 * Real.pi * (14 + 180 * α ^ 2))) ∧
    PhysicalPlanckScale.gravityCoupling planck =
      Real.exp (-(2 * Real.pi * (14 + 180 * α ^ 2))) *
          (PhysicalPlanckScale.hbar planck *
            PhysicalPlanckScale.causalSpeed planck) /
        n.massScale ^ 2 := by
  have h1 := pairCoupling_of_holds planck n α h
  have h2 := gravityCoupling_of_holds planck n α h
  unfold conjecturedPairCoupling exponent at h1 h2
  exact ⟨h1, h2⟩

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
#check GravityRegistrationConjecture.exponent_integers_not_registered
#check GravityRegistrationConjecture.holds_iff_pairCoupling
#check GravityRegistrationConjecture.consequences_of_holds
#check GravityRegistrationConjecture.conjecturedPairCoupling_lt
#check GravityRegistrationConjecture.log_conjecturedPairCoupling_scale
#check GravityRegistrationConjecture.stateCount_relation
