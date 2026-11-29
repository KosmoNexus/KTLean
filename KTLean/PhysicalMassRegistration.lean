import KTLean.PhysicalProjectionState
import Mathlib.Tactic

/-!
# Mass registration against the Planck scale

## Formal status

**Level 1 - Structural consequences of the Planck-scale token system for
an arbitrary positive mass scale. No particle is named and no magnitude
is inserted.**

## Developmental predecessor

`PhysicalProjectionState`

Given the positive token magnitudes `hbar`, `c`, `G` and one further
positive mass scale `m`, define

    mu     = m / mP             the registration of `m`,
    g      = G m^2 / (hbar c)   the pair coupling of `m`,
    lambda = hbar / (m c)       the reduced Compton length of `m`.

This module proves:

* `g = mu^2`;
* the tokenization step `G m^2 = mu^2 hbar c`, with `G` the unique such
  coupling;
* `lambda * mu = lP`, so the reduced Compton length has length depth
  `1 / mu`, its square has area depth `1 / g`, and that area depth is
  the square of that length depth;
* `hbar c / m^2` is the only monomial in `hbar`, `c` and `m` that
  carries the signature of `G`, and `G m^2 / (hbar c)` is dimensionless.

The module does not assert any value or formula for `mu`. It fixes the
form in which such a statement can be made: once `mu` is given, `G` is
determined in the units carried by `hbar`, `c` and `m`.
-/

namespace PhysicalMassRegistration

/-
## Algebraic core

Polynomial consequences of the defining relations, stated for real
numbers with no reference to the token system. Each is checked by
`linear_combination` after one cancellation of a nonzero factor.
-/

/-- If `g (A c) = G m^2`, `mu M = m`, `M^2 G = A c`, then `g = mu^2`. -/
theorem coupling_eq_sq {g μ M m G A c : ℝ} (hAc : A * c ≠ 0)
    (hg : g * (A * c) = G * m ^ 2) (hμ : μ * M = m)
    (hM : M ^ 2 * G = A * c) : g = μ ^ 2 := by
  apply mul_right_cancel₀ hAc
  linear_combination hg - G * (m + μ * M) * hμ + μ ^ 2 * hM

/-- If `mu M = m` and `M^2 G = A c`, then `G m^2 = mu^2 (A c)`. -/
theorem tokenization_relation {μ M m G A c : ℝ} (hμ : μ * M = m)
    (hM : M ^ 2 * G = A * c) : G * m ^ 2 = μ ^ 2 * (A * c) := by
  linear_combination μ ^ 2 * hM - G * (m + μ * M) * hμ

/-- If `l (m c) = A`, `mu M = m`, `M^2 G = A c`, then
`(l mu)^2 c^3 = A G`. -/
theorem compton_square_relation {l μ M m G A c : ℝ} (hAc : A * c ≠ 0)
    (hl : l * (m * c) = A) (hμ : μ * M = m)
    (hM : M ^ 2 * G = A * c) : (l * μ) ^ 2 * c ^ 3 = A * G := by
  have hOne : l * μ * M * c = A := by
    linear_combination (l * c) * hμ + hl
  apply mul_right_cancel₀ hAc
  linear_combination
    (c * G * (l * μ * M * c + A)) * hOne - ((l * μ) ^ 2 * c ^ 3) * hM

/-- If `d lP = l` and `l mu = lP` with `lP` nonzero, then `d mu = 1`. -/
theorem depth_mul_eq_one {d lP l μ : ℝ} (hlP : lP ≠ 0)
    (hd : d * lP = l) (hT : l * μ = lP) : d * μ = 1 := by
  apply mul_right_cancel₀ hlP
  linear_combination μ * hd + hT

/-- If `a lP^2 = l^2`, `g = mu^2` and `l mu = lP` with `lP` nonzero,
then `a g = 1`. -/
theorem area_depth_mul_eq_one {a lP l g μ : ℝ} (hlP : lP ≠ 0)
    (ha : a * lP ^ 2 = l ^ 2) (hg : g = μ ^ 2) (hT : l * μ = lP) :
    a * g = 1 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hlP)
  linear_combination g * ha + l ^ 2 * hg + (l * μ + lP) * hT

/-- If `a g = 1`, `d mu = 1` and `g = mu^2` with `mu` nonzero, then
`a = d^2`. -/
theorem area_depth_eq_sq {a d g μ : ℝ} (hμ : μ ≠ 0) (ha : a * g = 1)
    (hd : d * μ = 1) (hg : g = μ ^ 2) : a = d ^ 2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hμ)
  linear_combination ha - a * hg - (d * μ + 1) * hd

/-
## The mass scale
-/

/-- A positive mass scale to be registered against the Planck mass.
No numerical value is fixed here. -/
structure Normalization where
  massScale : ℝ
  massScale_positive : 0 < massScale

theorem massScale_ne_zero (n : Normalization) : n.massScale ≠ 0 :=
  ne_of_gt n.massScale_positive

theorem hbar_mul_causalSpeed_ne_zero
    (planck : PhysicalPlanckScale.Normalization) :
    PhysicalPlanckScale.hbar planck *
        PhysicalPlanckScale.causalSpeed planck ≠ 0 :=
  mul_ne_zero (PhysicalPlanckScale.hbar_ne_zero planck)
    (PhysicalPlanckScale.causalSpeed_ne_zero planck)

/-- The Planck mass in multiplied form: `mP^2 G = hbar c`. -/
theorem planckMass_sq_mul_gravityCoupling
    (planck : PhysicalPlanckScale.Normalization) :
    PhysicalPlanckScale.planckMass planck ^ 2 *
        PhysicalPlanckScale.gravityCoupling planck =
      PhysicalPlanckScale.hbar planck *
        PhysicalPlanckScale.causalSpeed planck := by
  rw [PhysicalPlanckScale.planckMass_sq planck]
  exact
    div_mul_cancel₀
      (PhysicalPlanckScale.hbar planck *
        PhysicalPlanckScale.causalSpeed planck)
      (PhysicalPlanckScale.gravityCoupling_ne_zero planck)

/-
## Registration
-/

/-- The registration of the mass scale: `mu = m / mP`. -/
noncomputable def registration
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    ℝ :=
  n.massScale / PhysicalPlanckScale.planckMass planck

theorem registration_positive
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    0 < registration planck n :=
  div_pos n.massScale_positive
    (PhysicalPlanckScale.planckMass_positive planck)

theorem registration_ne_zero
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    registration planck n ≠ 0 :=
  ne_of_gt (registration_positive planck n)

/-- Multiplying the registration by one Planck mass recovers the mass
scale. -/
theorem registration_mul_planckMass
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    registration planck n * PhysicalPlanckScale.planckMass planck =
      n.massScale := by
  unfold registration
  exact
    div_mul_cancel₀ n.massScale
      (PhysicalPlanckScale.planckMass_ne_zero planck)

/-- The registration is the unique multiple of the Planck mass equal to
the mass scale. -/
theorem registration_unique
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization)
    (candidate : ℝ)
    (hCandidate :
      candidate * PhysicalPlanckScale.planckMass planck = n.massScale) :
    candidate = registration planck n := by
  apply mul_right_cancel₀ (PhysicalPlanckScale.planckMass_ne_zero planck)
  linear_combination hCandidate - registration_mul_planckMass planck n

/-
## Pair coupling
-/

/-- The pair coupling of the mass scale: `g = G m^2 / (hbar c)`. -/
noncomputable def pairCoupling
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    ℝ :=
  PhysicalPlanckScale.gravityCoupling planck * n.massScale ^ 2 /
    (PhysicalPlanckScale.hbar planck *
      PhysicalPlanckScale.causalSpeed planck)

theorem pairCoupling_positive
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    0 < pairCoupling planck n :=
  div_pos
    (mul_pos (PhysicalPlanckScale.gravityCoupling_positive planck)
      (pow_pos n.massScale_positive 2))
    (mul_pos (PhysicalPlanckScale.hbar_positive planck)
      (PhysicalPlanckScale.causalSpeed_positive planck))

theorem pairCoupling_mul
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    pairCoupling planck n *
        (PhysicalPlanckScale.hbar planck *
          PhysicalPlanckScale.causalSpeed planck) =
      PhysicalPlanckScale.gravityCoupling planck * n.massScale ^ 2 := by
  unfold pairCoupling
  exact
    div_mul_cancel₀
      (PhysicalPlanckScale.gravityCoupling planck * n.massScale ^ 2)
      (hbar_mul_causalSpeed_ne_zero planck)

/-- The pair coupling is the square of the registration: `g = mu^2`. -/
theorem pairCoupling_eq_registration_sq
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    pairCoupling planck n = registration planck n ^ 2 :=
  coupling_eq_sq (hbar_mul_causalSpeed_ne_zero planck)
    (pairCoupling_mul planck n)
    (registration_mul_planckMass planck n)
    (planckMass_sq_mul_gravityCoupling planck)

/-
## The tokenization step
-/

/-- The tokenization step in multiplied form:
`G m^2 = mu^2 (hbar c)`. -/
theorem gravityCoupling_mul_massScale_sq
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    PhysicalPlanckScale.gravityCoupling planck * n.massScale ^ 2 =
      registration planck n ^ 2 *
        (PhysicalPlanckScale.hbar planck *
          PhysicalPlanckScale.causalSpeed planck) :=
  tokenization_relation (registration_mul_planckMass planck n)
    (planckMass_sq_mul_gravityCoupling planck)

/-- The tokenization step: `G = mu^2 (hbar c) / m^2`. -/
theorem gravityCoupling_eq
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    PhysicalPlanckScale.gravityCoupling planck =
      registration planck n ^ 2 *
          (PhysicalPlanckScale.hbar planck *
            PhysicalPlanckScale.causalSpeed planck) /
        n.massScale ^ 2 :=
  (eq_div_iff (pow_ne_zero 2 (massScale_ne_zero n))).mpr
    (gravityCoupling_mul_massScale_sq planck n)

/-- The gravitational coupling is the unique magnitude satisfying the
tokenization step for the given registration. -/
theorem gravityCoupling_unique
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization)
    (candidate : ℝ)
    (hCandidate :
      candidate * n.massScale ^ 2 =
        registration planck n ^ 2 *
          (PhysicalPlanckScale.hbar planck *
            PhysicalPlanckScale.causalSpeed planck)) :
    candidate = PhysicalPlanckScale.gravityCoupling planck := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (massScale_ne_zero n))
  linear_combination
    hCandidate - gravityCoupling_mul_massScale_sq planck n

/-
## The reduced Compton length and the projection depths
-/

/-- The reduced Compton length of the mass scale:
`lambda = hbar / (m c)`. -/
noncomputable def reducedComptonLength
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    ℝ :=
  PhysicalPlanckScale.hbar planck /
    (n.massScale * PhysicalPlanckScale.causalSpeed planck)

theorem reducedComptonLength_positive
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    0 < reducedComptonLength planck n :=
  div_pos (PhysicalPlanckScale.hbar_positive planck)
    (mul_pos n.massScale_positive
      (PhysicalPlanckScale.causalSpeed_positive planck))

theorem reducedComptonLength_mul
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    reducedComptonLength planck n *
        (n.massScale * PhysicalPlanckScale.causalSpeed planck) =
      PhysicalPlanckScale.hbar planck := by
  unfold reducedComptonLength
  exact
    div_mul_cancel₀ (PhysicalPlanckScale.hbar planck)
      (mul_ne_zero (massScale_ne_zero n)
        (PhysicalPlanckScale.causalSpeed_ne_zero planck))

/-- The reduced Compton length times the registration is the Planck
length: `lambda * mu = lP`. -/
theorem reducedComptonLength_mul_registration
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    reducedComptonLength planck n * registration planck n =
      PhysicalPlanckScale.planckLength planck := by
  have hPositive :
      0 < reducedComptonLength planck n * registration planck n :=
    mul_pos (reducedComptonLength_positive planck n)
      (registration_positive planck n)
  have hSquare :
      (reducedComptonLength planck n * registration planck n) ^ 2 =
        PhysicalPlanckScale.lengthRadicand planck := by
    unfold PhysicalPlanckScale.lengthRadicand
    exact
      (eq_div_iff
        (pow_ne_zero 3
          (PhysicalPlanckScale.causalSpeed_ne_zero planck))).mpr
        (compton_square_relation
          (hbar_mul_causalSpeed_ne_zero planck)
          (reducedComptonLength_mul planck n)
          (registration_mul_planckMass planck n)
          (planckMass_sq_mul_gravityCoupling planck))
  exact
    PhysicalPlanckScale.planckLength_unique planck _ hPositive hSquare

/-- In the length grammar, the reduced Compton length has depth
`1 / mu`. -/
theorem lengthDepth_mul_registration
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization)
    (projection : PhysicalProjectionState.Normalization)
    (hLength : projection.lengthScale = reducedComptonLength planck n) :
    PhysicalProjectionState.lengthDepth planck projection *
        registration planck n = 1 :=
  depth_mul_eq_one (PhysicalPlanckScale.planckLength_ne_zero planck)
    ((PhysicalProjectionState.lengthDepth_mul_planckLength
      planck projection).trans hLength)
    (reducedComptonLength_mul_registration planck n)

/-- In the area grammar, the squared reduced Compton length has depth
`1 / g`. -/
theorem areaDepth_mul_pairCoupling
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization)
    (projection : PhysicalProjectionState.Normalization)
    (hArea :
      projection.areaScale = reducedComptonLength planck n ^ 2) :
    PhysicalProjectionState.areaDepth planck projection *
        pairCoupling planck n = 1 :=
  area_depth_mul_eq_one
    (PhysicalPlanckScale.planckLength_ne_zero planck)
    ((PhysicalProjectionState.areaDepth_mul_planckArea
      planck projection).trans hArea)
    (pairCoupling_eq_registration_sq planck n)
    (reducedComptonLength_mul_registration planck n)

/-- For the same mass scale, the area depth is the square of the length
depth. In logarithms the two grammars differ by a factor of two. -/
theorem areaDepth_eq_lengthDepth_sq
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization)
    (projection : PhysicalProjectionState.Normalization)
    (hLength : projection.lengthScale = reducedComptonLength planck n)
    (hArea :
      projection.areaScale = reducedComptonLength planck n ^ 2) :
    PhysicalProjectionState.areaDepth planck projection =
      PhysicalProjectionState.lengthDepth planck projection ^ 2 :=
  area_depth_eq_sq (registration_ne_zero planck n)
    (areaDepth_mul_pairCoupling planck n projection hArea)
    (lengthDepth_mul_registration planck n projection hLength)
    (pairCoupling_eq_registration_sq planck n)

/-
## Dimensional status
-/

/-- The signature of the monomial `hbar^a c^b m^e`, from the signatures
`M L^2 T^-1` of `hbar`, `L T^-1` of `c` and `M` of `m`. -/
def monomialSignature (a b e : ℤ) : PhysicalTokenInterface.Signature where
  mass := a + e
  length := 2 * a + b
  time := -a - b

/-- The product of two signatures. -/
def signatureProduct (s t : PhysicalTokenInterface.Signature) :
    PhysicalTokenInterface.Signature where
  mass := s.mass + t.mass
  length := s.length + t.length
  time := s.time + t.time

/-- The three generators carry the registered signatures. -/
theorem monomialSignature_generators :
    monomialSignature 1 0 0 = PhysicalTokenInterface.actionSignature ∧
    monomialSignature 0 1 0 = PhysicalTokenInterface.causalSignature ∧
    monomialSignature 0 0 1 = PhysicalPlanckScale.massSignature := by
  decide

/-- `hbar c / m^2` carries the signature of the gravitational
coupling. -/
theorem monomialSignature_gravity :
    monomialSignature 1 1 (-2) =
      PhysicalTokenInterface.gravitySignature := by
  decide

/-- `hbar c / m^2` is the only monomial in `hbar`, `c` and `m` carrying
the signature of the gravitational coupling. -/
theorem monomialSignature_gravity_unique (a b e : ℤ)
    (h :
      monomialSignature a b e =
        PhysicalTokenInterface.gravitySignature) :
    a = 1 ∧ b = 1 ∧ e = -2 := by
  injection h with hMass hLength hTime
  omega

/-- The pair coupling `G m^2 / (hbar c)` is dimensionless. -/
theorem pairCoupling_signature_dimensionless :
    signatureProduct PhysicalTokenInterface.gravitySignature
        (monomialSignature (-1) (-1) 2) =
      PhysicalTokenInterface.dimensionlessSignature := by
  decide

/-
## Capstone
-/

/-- For any positive mass scale, the registration `mu = m / mP` is
positive, the pair coupling is `mu^2`, the gravitational coupling
satisfies `G m^2 = mu^2 hbar c`, and the reduced Compton length is
`lP / mu`. -/
theorem physical_mass_registration_emerges
    (planck : PhysicalPlanckScale.Normalization) (n : Normalization) :
    0 < registration planck n ∧
    pairCoupling planck n = registration planck n ^ 2 ∧
    PhysicalPlanckScale.gravityCoupling planck * n.massScale ^ 2 =
      registration planck n ^ 2 *
        (PhysicalPlanckScale.hbar planck *
          PhysicalPlanckScale.causalSpeed planck) ∧
    reducedComptonLength planck n * registration planck n =
      PhysicalPlanckScale.planckLength planck :=
  ⟨registration_positive planck n,
    pairCoupling_eq_registration_sq planck n,
    gravityCoupling_mul_massScale_sq planck n,
    reducedComptonLength_mul_registration planck n⟩

end PhysicalMassRegistration

#check PhysicalMassRegistration.pairCoupling_eq_registration_sq
#check PhysicalMassRegistration.gravityCoupling_eq
#check PhysicalMassRegistration.gravityCoupling_unique
#check PhysicalMassRegistration.reducedComptonLength_mul_registration
#check PhysicalMassRegistration.areaDepth_eq_lengthDepth_sq
#check PhysicalMassRegistration.monomialSignature_gravity_unique
#check PhysicalMassRegistration.physical_mass_registration_emerges
