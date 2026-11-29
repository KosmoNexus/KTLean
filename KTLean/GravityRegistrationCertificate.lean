import KTLean.GravityRegistrationConjecture
import KTLean.PhysicalAlphaCertifiedValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Certified enclosures of the conjectured pair coupling

## Formal status

**Certified numerical enclosures of a conjectured formula. The
enclosures are theorems. The conjecture is not asserted.**

## Developmental predecessors

* `GravityRegistrationConjecture`
* `PhysicalAlphaCertifiedValue`

`GravityRegistrationConjecture` defines the conjectured registration and
pair coupling

    mu(alpha) = exp (-pi (14 + 180 alpha^2)),
    g(alpha)  = exp (-2 pi (14 + 180 alpha^2)) = mu(alpha)^2.

This module encloses them between explicit rationals on three sets of
inputs, each stated for `x = 1 / alpha`.

1. For every `x` with `137.035999 <= x <= 137.036`,

       5.90617529e-39 < g(1/x) < 5.90617530e-39.

2. At `x = 137.035999177`,

       5.906175292195e-39 < g(1/x)  < 5.906175292196e-39,
       7.685164469e-20    < mu(1/x) < 7.685164470e-20,
       88.024820163 < 2 pi (14 + 180 / x^2) < 88.024820164,
       0.009585243800 < 180 / x^2 < 0.009585243801.

3. For every `x` with `137.035999101495 <= x <= 137.035999101498`,

       5.9061752918035e-39 < g(1/x) < 5.9061752918036e-39.

The number `137.035999177` is the CODATA 2022 recommended value of
`1 / alpha`, entered as an exact rational. The interval in item 3 is the
enclosure reported for the corrected Kosmoplex expression (see
`PhysicalAlphaProjectionCorrection`). Both are inputs. This module does
not assert that `alpha` takes either value. The interval in item 1
contains both.

Every quantity certified here is dimensionless. No mass, and no value of
`hbar`, `c` or `G`, enters this module. A gravitational coupling in units
follows from `GravityRegistrationConjecture.gravityCoupling_of_holds`
only after the conjecture is assumed and those magnitudes are supplied.

## Method

* `pi` is bounded by Mathlib's `Real.pi_gt_d20` and `Real.pi_lt_d20`, and
  `e` by `Real.exp_one_near_20`.
* `2 pi (14 + 180 / x^2)` is enclosed as `88 + u`, with `u` between two
  explicit decimals near `0.0248`.
* `exp 88 = e^88` is bounded by the 88th powers of the bounds on `e`.
* `exp u` is bounded below by its Taylor polynomial of degree nine and
  above by that polynomial plus Mathlib's remainder bound.

The order argument is proved once, for arbitrary bounds. Each enclosure
then reduces to inequalities between explicit rationals, which `norm_num`
checks. Nothing is delegated to compiled evaluation.

## Link to the alpha certificate

`PhysicalAlphaCertifiedValue.InverseIntervalCertificate` is the interface
through which a certified Kosmoplex value of `1 / alpha` will enter the
formal layer. No such certificate exists yet. The last section proves
that any certificate whose rational endpoints lie inside the interval of
item 1, or of item 3, carries the corresponding enclosure to the
conjectured coupling at that `alpha`.
-/

namespace GravityRegistrationCertificate

open GravityRegistrationConjecture

/-
## Bounds on e and on exp 88
-/

theorem exp_one_gt : (2.7182818284590452353 : ℝ) < Real.exp 1 :=
  lt_of_lt_of_le (by norm_num)
    (sub_le_comm.1 (abs_sub_le_iff.1 Real.exp_one_near_20).2)

theorem exp_one_lt : Real.exp 1 < (2.7182818284590452354 : ℝ) :=
  lt_of_le_of_lt
    (sub_le_iff_le_add.1 (abs_sub_le_iff.1 Real.exp_one_near_20).1)
    (by norm_num)

theorem exp_eightyEight_eq : Real.exp 88 = Real.exp 1 ^ 88 := by
  rw [← Real.exp_nat_mul]
  norm_num

theorem exp_eightyEight_gt :
    (165163625499400185230481501000000000000 : ℝ) < Real.exp 88 := by
  rw [exp_eightyEight_eq]
  exact
    lt_of_lt_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt) 88)

theorem exp_eightyEight_lt :
    Real.exp 88 < (165163625499400185765172162000000000000 : ℝ) := by
  rw [exp_eightyEight_eq]
  exact
    lt_of_le_of_lt
      (pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1))
        (le_of_lt exp_one_lt) 88)
      (by norm_num)

/-
## The order argument, for arbitrary bounds
-/

/-- An upper bound on `exp u` gives an upper bound on `exp (88 + u)`. -/
theorem exp_add_le {u t B : ℝ} (ht : Real.exp u ≤ t)
    (hB : 165163625499400185765172162000000000000 * t ≤ B) :
    Real.exp (88 + u) ≤ B := by
  rw [Real.exp_add]
  exact
    le_trans
      (mul_le_mul (le_of_lt exp_eightyEight_lt) ht
        (le_of_lt (Real.exp_pos u)) (by norm_num))
      hB

/-- A lower bound on `exp u` gives a lower bound on `exp (88 + u)`. -/
theorem le_exp_add {u s B : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ Real.exp u)
    (hB : B ≤ 165163625499400185230481501000000000000 * s) :
    B ≤ Real.exp (88 + u) := by
  rw [Real.exp_add]
  exact
    le_trans hB
      (mul_le_mul (le_of_lt exp_eightyEight_gt) hs hs₀
        (le_of_lt (Real.exp_pos 88)))

/-- Inversion reverses a closed interval of positive numbers. -/
theorem inv_bounds_of_box {x xL xU : ℝ} (hxL : 0 < xL) (h₁ : xL ≤ x)
    (h₂ : x ≤ xU) :
    xU⁻¹ ≤ x⁻¹ ∧ x⁻¹ ≤ xL⁻¹ :=
  ⟨inv_anti₀ (lt_of_lt_of_le hxL h₁) h₂, inv_anti₀ hxL h₁⟩

/-- Bounds on the exponent over an interval of nonnegative `alpha`. -/
theorem exponent_bounds_of_box {α aL aU EL EU : ℝ} (haL : 0 ≤ aL)
    (h₁ : aL ≤ α) (h₂ : α ≤ aU) (hEL : EL ≤ 14 + 180 * aL ^ 2)
    (hEU : 14 + 180 * aU ^ 2 ≤ EU) :
    EL ≤ exponent α ∧ exponent α ≤ EU := by
  have s₁ : aL ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ haL h₁ 2
  have s₂ : α ^ 2 ≤ aU ^ 2 := pow_le_pow_left₀ (le_trans haL h₁) h₂ 2
  unfold exponent
  constructor
  · linarith
  · linarith

/-- Bounds on the exponent and on `pi` enclose `2 pi` times the
exponent. -/
theorem window_of_exponent_bounds {E EL EU pL pU uL uU : ℝ}
    (hpL : pL < Real.pi) (hpU : Real.pi < pU) (hEL : 0 < EL)
    (h₁ : EL ≤ E) (h₂ : E ≤ EU) (hL : 88 + uL ≤ 2 * pL * EL)
    (hU : 2 * pU * EU ≤ 88 + uU) :
    88 + uL < 2 * Real.pi * E ∧ 2 * Real.pi * E < 88 + uU := by
  have hEU : 0 < EU := by linarith
  have a₁ : Real.pi * EL ≤ Real.pi * E :=
    mul_le_mul_of_nonneg_left h₁ (le_of_lt Real.pi_pos)
  have a₂ : pL * EL < Real.pi * EL := mul_lt_mul_of_pos_right hpL hEL
  have b₁ : Real.pi * E ≤ Real.pi * EU :=
    mul_le_mul_of_nonneg_left h₂ (le_of_lt Real.pi_pos)
  have b₂ : Real.pi * EU < pU * EU := mul_lt_mul_of_pos_right hpU hEU
  constructor
  · linarith
  · linarith

/-- The same enclosure of `2 pi` times the exponent, stated for an
interval of `x = 1 / alpha`. -/
theorem window_of_inverse_box {x xL xU EL EU pL pU uL uU : ℝ}
    (hxL : 0 < xL) (h₁ : xL ≤ x) (h₂ : x ≤ xU) (hEL₀ : 0 < EL)
    (hEL : EL ≤ 14 + 180 * xU⁻¹ ^ 2) (hEU : 14 + 180 * xL⁻¹ ^ 2 ≤ EU)
    (hpL : pL < Real.pi) (hpU : Real.pi < pU)
    (hwL : 88 + uL ≤ 2 * pL * EL) (hwU : 2 * pU * EU ≤ 88 + uU) :
    88 + uL < 2 * Real.pi * exponent x⁻¹ ∧
      2 * Real.pi * exponent x⁻¹ < 88 + uU := by
  obtain ⟨hi₁, hi₂⟩ := inv_bounds_of_box hxL h₁ h₂
  have hxU : 0 < xU := lt_of_lt_of_le (lt_of_lt_of_le hxL h₁) h₂
  obtain ⟨hE₁, hE₂⟩ :=
    exponent_bounds_of_box (le_of_lt (inv_pos.mpr hxU)) hi₁ hi₂ hEL hEU
  exact window_of_exponent_bounds hpL hpU hEL₀ hE₁ hE₂ hwL hwU

/-- An enclosure of `2 pi` times the exponent, with bounds on the
exponential at its two ends, encloses the conjectured pair coupling. -/
theorem enclosure_of_window {α uL uU BL BU L U : ℝ}
    (hW₁ : 88 + uL < 2 * Real.pi * exponent α)
    (hW₂ : 2 * Real.pi * exponent α < 88 + uU) (hBL₀ : 0 < BL)
    (hBL : BL ≤ Real.exp (88 + uL)) (hBU : Real.exp (88 + uU) ≤ BU)
    (hL : L ≤ 1 / BU) (hU : 1 / BL ≤ U) :
    L < conjecturedPairCoupling α ∧ conjecturedPairCoupling α < U := by
  have hx₁ : BL < Real.exp (2 * Real.pi * exponent α) :=
    lt_of_le_of_lt hBL (Real.exp_lt_exp.mpr hW₁)
  have hx₂ : Real.exp (2 * Real.pi * exponent α) < BU :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr hW₂) hBU
  have hg :
      conjecturedPairCoupling α =
        1 / Real.exp (2 * Real.pi * exponent α) := by
    unfold conjecturedPairCoupling
    rw [Real.exp_neg, one_div]
  rw [hg]
  exact
    ⟨lt_of_le_of_lt hL (one_div_lt_one_div_of_lt (Real.exp_pos _) hx₂),
      lt_of_lt_of_le (one_div_lt_one_div_of_lt hBL₀ hx₁) hU⟩

/-- The whole argument. Every hypothesis except the two on `x`, the two
on `pi` and the two Taylor bounds is an inequality between the supplied
bounds. -/
theorem enclosure_of_inverse_box
    {x xL xU EL EU pL pU uL uU s t BL BU L U : ℝ}
    (hxL : 0 < xL) (h₁ : xL ≤ x) (h₂ : x ≤ xU) (hEL₀ : 0 < EL)
    (hEL : EL ≤ 14 + 180 * xU⁻¹ ^ 2) (hEU : 14 + 180 * xL⁻¹ ^ 2 ≤ EU)
    (hpL : pL < Real.pi) (hpU : Real.pi < pU)
    (hwL : 88 + uL ≤ 2 * pL * EL) (hwU : 2 * pU * EU ≤ 88 + uU)
    (hs₀ : 0 ≤ s) (hs : s ≤ Real.exp uL) (ht : Real.exp uU ≤ t)
    (hBL₀ : 0 < BL)
    (hBL : BL ≤ 165163625499400185230481501000000000000 * s)
    (hBU : 165163625499400185765172162000000000000 * t ≤ BU)
    (hL : L ≤ 1 / BU) (hU : 1 / BL ≤ U) :
    L < conjecturedPairCoupling x⁻¹ ∧ conjecturedPairCoupling x⁻¹ < U := by
  obtain ⟨hW₁, hW₂⟩ :=
    window_of_inverse_box hxL h₁ h₂ hEL₀ hEL hEU hpL hpU hwL hwU
  exact
    enclosure_of_window hW₁ hW₂ hBL₀ (le_exp_add hs₀ hs hBL)
      (exp_add_le ht hBU) hL hU

/-- An enclosure of the pair coupling gives one of the registration,
which is its positive square root. -/
theorem registration_bounds_of_pairCoupling_bounds {α a b L U : ℝ}
    (hb : 0 ≤ b) (haL : a ^ 2 ≤ L) (hUb : U ≤ b ^ 2)
    (h : L < conjecturedPairCoupling α ∧ conjecturedPairCoupling α < U) :
    a < conjecturedRegistration α ∧ conjecturedRegistration α < b := by
  rw [conjecturedPairCoupling_eq_sq α] at h
  exact
    ⟨lt_of_pow_lt_pow_left₀ 2
        (le_of_lt (conjecturedRegistration_positive α))
        (lt_of_le_of_lt haL h.1),
      lt_of_pow_lt_pow_left₀ 2 hb (lt_of_lt_of_le h.2 hUb)⟩

/-
## Item 1. The interval 137.035999 <= 1 / alpha <= 137.036
-/

theorem le_exp_small_wide :
    (1.02513074730813940348294239166 : ℝ) ≤
      Real.exp 0.024820162804901319141988138812 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

theorem exp_small_le_wide :
    Real.exp (0.024820163683880025016690346864 : ℝ) ≤
      1.025130748209207501500253859269 := by
  refine
    le_trans
      (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by norm_num))
      ?_
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

/-- For every `x` with `137.035999 <= x <= 137.036`, the conjectured
pair coupling at `alpha = 1 / x` lies strictly between `5.90617529e-39`
and `5.90617530e-39`. -/
theorem conjecturedPairCoupling_enclosure {x : ℝ}
    (h₁ : 137.035999 ≤ x) (h₂ : x ≤ 137.036) :
    5.90617529e-39 < conjecturedPairCoupling x⁻¹ ∧
      conjecturedPairCoupling x⁻¹ < 5.90617530e-39 :=
  enclosure_of_inverse_box
    (EL := 14.00958524368553519443702175007)
    (EU := 14.0095852438254290003049038936)
    (BL := 169314310836321780975727134538738121471)
    (BU := 169314310985145455414243021709639377221)
    (by norm_num) h₁ h₂ (by norm_num) (by norm_num) (by norm_num)
    Real.pi_gt_d20 Real.pi_lt_d20 (by norm_num) (by norm_num)
    (by norm_num) le_exp_small_wide exp_small_le_wide
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The same enclosure, stated for `alpha`. -/
theorem conjecturedPairCoupling_enclosure_of_alpha {α : ℝ}
    (h₁ : 137.035999 ≤ α⁻¹) (h₂ : α⁻¹ ≤ 137.036) :
    5.90617529e-39 < conjecturedPairCoupling α ∧
      conjecturedPairCoupling α < 5.90617530e-39 := by
  have h := conjecturedPairCoupling_enclosure h₁ h₂
  rwa [inv_inv] at h

/-- If the conjecture holds for a mass scale at an `alpha` in the
interval, the pair coupling of that mass scale lies in the enclosure. -/
theorem pairCoupling_enclosure_of_holds
    (planck : PhysicalPlanckScale.Normalization)
    (n : PhysicalMassRegistration.Normalization) {α : ℝ}
    (h₁ : 137.035999 ≤ α⁻¹) (h₂ : α⁻¹ ≤ 137.036)
    (h : Holds planck n α) :
    5.90617529e-39 < PhysicalMassRegistration.pairCoupling planck n ∧
      PhysicalMassRegistration.pairCoupling planck n <
        5.90617530e-39 := by
  rw [pairCoupling_of_holds planck n α h]
  exact conjecturedPairCoupling_enclosure_of_alpha h₁ h₂

/-
## Item 2. The reference value 1 / alpha = 137.035999177
-/

theorem le_exp_small_codata2022 :
    (1.025130748049718446420317403388 : ℝ) ≤
      Real.exp 0.024820163528300792444722063198 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

theorem exp_small_le_codata2022 :
    Real.exp (0.024820163528300792724913768081 : ℝ) ≤
      1.025130748049718446707577430691 := by
  refine
    le_trans
      (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by norm_num))
      ?_
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

/-- At `1 / alpha = 137.035999177`, the conjectured pair coupling lies
strictly between `5.906175292195e-39` and `5.906175292196e-39`. -/
theorem conjecturedPairCoupling_enclosure_codata2022 :
    5.906175292195e-39 <
        conjecturedPairCoupling (137.035999177 : ℝ)⁻¹ ∧
      conjecturedPairCoupling (137.035999177 : ℝ)⁻¹ <
        5.906175292196e-39 :=
  enclosure_of_inverse_box
    (x := 137.035999177) (xL := 137.035999177) (xU := 137.035999177)
    (EL := 14.009585243800667796443225427044)
    (EU := 14.009585243800667796443225427045)
    (BL := 169314310958803664301639350866120390669)
    (BU := 169314310958803664897212095722668972023)
    (by norm_num) (le_refl _) (le_refl _) (by norm_num) (by norm_num)
    (by norm_num) Real.pi_gt_d20 Real.pi_lt_d20 (by norm_num)
    (by norm_num) (by norm_num) le_exp_small_codata2022
    exp_small_le_codata2022 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- At the same value, the conjectured registration lies strictly
between `7.685164469e-20` and `7.685164470e-20`. -/
theorem conjecturedRegistration_enclosure_codata2022 :
    7.685164469e-20 <
        conjecturedRegistration (137.035999177 : ℝ)⁻¹ ∧
      conjecturedRegistration (137.035999177 : ℝ)⁻¹ < 7.685164470e-20 :=
  registration_bounds_of_pairCoupling_bounds (by norm_num) (by norm_num)
    (by norm_num) conjecturedPairCoupling_enclosure_codata2022

/-- At the same value, `2 pi (14 + 180 alpha^2)` lies strictly between
`88.024820163` and `88.024820164`. -/
theorem exponent_window_codata2022 :
    88.024820163 < 2 * Real.pi * exponent (137.035999177 : ℝ)⁻¹ ∧
      2 * Real.pi * exponent (137.035999177 : ℝ)⁻¹ < 88.024820164 := by
  obtain ⟨h₁, h₂⟩ :=
    window_of_inverse_box
      (x := 137.035999177) (xL := 137.035999177) (xU := 137.035999177)
      (EL := 14.009585243800667796443225427044)
      (EU := 14.009585243800667796443225427045)
      (uL := 0.024820163528300792444722063198)
      (uU := 0.024820163528300792724913768081)
      (by norm_num) (le_refl _) (le_refl _) (by norm_num) (by norm_num)
      (by norm_num) Real.pi_gt_d20 Real.pi_lt_d20 (by norm_num)
      (by norm_num)
  exact ⟨lt_of_le_of_lt (by norm_num) h₁, lt_of_lt_of_le h₂ (by norm_num)⟩

/-- At the same value, `180 alpha^2` lies strictly between
`0.009585243800` and `0.009585243801`. -/
theorem alpha_term_codata2022 :
    0.009585243800 < 180 * (137.035999177 : ℝ)⁻¹ ^ 2 ∧
      180 * (137.035999177 : ℝ)⁻¹ ^ 2 < 0.009585243801 := by
  constructor
  · norm_num
  · norm_num

/-- If the conjecture holds for a mass scale at this value, the pair
coupling of that mass scale lies in the enclosure. -/
theorem pairCoupling_enclosure_of_holds_codata2022
    (planck : PhysicalPlanckScale.Normalization)
    (n : PhysicalMassRegistration.Normalization)
    (h : Holds planck n (137.035999177 : ℝ)⁻¹) :
    5.906175292195e-39 <
        PhysicalMassRegistration.pairCoupling planck n ∧
      PhysicalMassRegistration.pairCoupling planck n <
        5.906175292196e-39 := by
  rw [pairCoupling_of_holds planck n _ h]
  exact conjecturedPairCoupling_enclosure_codata2022

/-- If the conjecture holds for a mass scale at this value, the
registration of that mass scale lies in the enclosure. -/
theorem registration_enclosure_of_holds_codata2022
    (planck : PhysicalPlanckScale.Normalization)
    (n : PhysicalMassRegistration.Normalization)
    (h : Holds planck n (137.035999177 : ℝ)⁻¹) :
    7.685164469e-20 <
        PhysicalMassRegistration.registration planck n ∧
      PhysicalMassRegistration.registration planck n <
        7.685164470e-20 := by
  have h' :
      PhysicalMassRegistration.registration planck n =
        conjecturedRegistration (137.035999177 : ℝ)⁻¹ := h
  rw [h']
  exact conjecturedRegistration_enclosure_codata2022

/-
## Item 3. The interval reported for the corrected Kosmoplex expression
-/

theorem le_exp_small_kosmoplex :
    (1.025130748117750890493996102313 : ℝ) ≤
      Real.exp 0.024820163594665443198639042476 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

theorem exp_small_le_kosmoplex :
    Real.exp (0.024820163594668080414970535684 : ℝ) ≤
      1.025130748117753593985573849579 := by
  refine
    le_trans
      (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by norm_num))
      ?_
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

/-- For every `x` with `137.035999101495 <= x <= 137.035999101498`, the
conjectured pair coupling at `alpha = 1 / x` lies strictly between
`5.9061752918035e-39` and `5.9061752918036e-39`. -/
theorem conjecturedPairCoupling_enclosure_kosmoplex {x : ℝ}
    (h₁ : 137.035999101495 ≤ x) (h₂ : x ≤ 137.035999101498) :
    5.9061752918035e-39 < conjecturedPairCoupling x⁻¹ ∧
      conjecturedPairCoupling x⁻¹ < 5.9061752918036e-39 :=
  enclosure_of_inverse_box
    (EL := 14.009585243811230058657278592772)
    (EU := 14.009585243811230478338699857746)
    (BL := 169314310970040149416433307037934509494)
    (BU := 169314310970040596483031632192421779780)
    (by norm_num) h₁ h₂ (by norm_num) (by norm_num) (by norm_num)
    Real.pi_gt_d20 Real.pi_lt_d20 (by norm_num) (by norm_num)
    (by norm_num) le_exp_small_kosmoplex exp_small_le_kosmoplex
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-
## Link to the alpha certificate
-/

/-- Rational endpoints of an alpha certificate that lie inside an
interval place the certified inverse inside that interval. -/
theorem alphaInverseValue_bounds_of_certificate
    {context : PhysicalCanonicalStateCount.Context}
    {criterion : PhysicalCanonicalStateCount.Criterion}
    {canonicalCertification :
      PhysicalCanonicalStateCount.Certification context criterion}
    (certificate :
      PhysicalAlphaCertifiedValue.InverseIntervalCertificate
        canonicalCertification)
    {xL xU : ℝ} (h₁ : xL ≤ (certificate.lower : ℝ))
    (h₂ : (certificate.upper : ℝ) ≤ xU) :
    xL ≤
        PhysicalAlphaCertifiedValue.alphaInverseValue
          canonicalCertification ∧
      PhysicalAlphaCertifiedValue.alphaInverseValue
          canonicalCertification ≤ xU :=
  ⟨le_trans h₁ (le_of_lt certificate.lower_lt_value),
    le_trans (le_of_lt certificate.value_lt_upper) h₂⟩

/-- A certificate with endpoints inside the interval of item 1 carries
that enclosure to the conjectured coupling at the certified alpha. -/
theorem conjecturedPairCoupling_enclosure_of_certificate
    {context : PhysicalCanonicalStateCount.Context}
    {criterion : PhysicalCanonicalStateCount.Criterion}
    {canonicalCertification :
      PhysicalCanonicalStateCount.Certification context criterion}
    (certificate :
      PhysicalAlphaCertifiedValue.InverseIntervalCertificate
        canonicalCertification)
    (h₁ : (137.035999 : ℝ) ≤ (certificate.lower : ℝ))
    (h₂ : (certificate.upper : ℝ) ≤ 137.036) :
    5.90617529e-39 <
        conjecturedPairCoupling
          (PhysicalAlphaCertifiedValue.alphaValue
            canonicalCertification) ∧
      conjecturedPairCoupling
          (PhysicalAlphaCertifiedValue.alphaValue
            canonicalCertification) <
        5.90617530e-39 := by
  obtain ⟨b₁, b₂⟩ :=
    alphaInverseValue_bounds_of_certificate certificate h₁ h₂
  change
    5.90617529e-39 <
        conjecturedPairCoupling
          (PhysicalAlphaCertifiedValue.alphaInverseValue
            canonicalCertification)⁻¹ ∧
      conjecturedPairCoupling
          (PhysicalAlphaCertifiedValue.alphaInverseValue
            canonicalCertification)⁻¹ <
        5.90617530e-39
  exact conjecturedPairCoupling_enclosure b₁ b₂

/-- A certificate with endpoints inside the interval of item 3 carries
that enclosure to the conjectured coupling at the certified alpha. -/
theorem conjecturedPairCoupling_enclosure_of_certificate_kosmoplex
    {context : PhysicalCanonicalStateCount.Context}
    {criterion : PhysicalCanonicalStateCount.Criterion}
    {canonicalCertification :
      PhysicalCanonicalStateCount.Certification context criterion}
    (certificate :
      PhysicalAlphaCertifiedValue.InverseIntervalCertificate
        canonicalCertification)
    (h₁ : (137.035999101495 : ℝ) ≤ (certificate.lower : ℝ))
    (h₂ : (certificate.upper : ℝ) ≤ 137.035999101498) :
    5.9061752918035e-39 <
        conjecturedPairCoupling
          (PhysicalAlphaCertifiedValue.alphaValue
            canonicalCertification) ∧
      conjecturedPairCoupling
          (PhysicalAlphaCertifiedValue.alphaValue
            canonicalCertification) <
        5.9061752918036e-39 := by
  obtain ⟨b₁, b₂⟩ :=
    alphaInverseValue_bounds_of_certificate certificate h₁ h₂
  change
    5.9061752918035e-39 <
        conjecturedPairCoupling
          (PhysicalAlphaCertifiedValue.alphaInverseValue
            canonicalCertification)⁻¹ ∧
      conjecturedPairCoupling
          (PhysicalAlphaCertifiedValue.alphaInverseValue
            canonicalCertification)⁻¹ <
        5.9061752918036e-39
  exact conjecturedPairCoupling_enclosure_kosmoplex b₁ b₂

end GravityRegistrationCertificate

#check GravityRegistrationCertificate.enclosure_of_inverse_box
#check GravityRegistrationCertificate.conjecturedPairCoupling_enclosure
#check GravityRegistrationCertificate.conjecturedPairCoupling_enclosure_codata2022
#check GravityRegistrationCertificate.conjecturedRegistration_enclosure_codata2022
#check GravityRegistrationCertificate.exponent_window_codata2022
#check GravityRegistrationCertificate.conjecturedPairCoupling_enclosure_kosmoplex
#check GravityRegistrationCertificate.conjecturedPairCoupling_enclosure_of_certificate
