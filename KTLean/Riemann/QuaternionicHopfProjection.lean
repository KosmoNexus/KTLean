import KTLean.Riemann.HopfGaugeQuotient
import KTLean.CayleyDicksonQuaternion
import Mathlib.Tactic

/-!
# Module 17 — Quaternionic Hopf Projection

Formal status: algebraic geometry of the quaternionic Hopf map.

A quaternionic pair contains eight real coordinates. Restricting to
unit norm produces S^7. The map defined here sends the pair to a
quaternion and a real scalar: five real coordinates satisfying one
unit-sphere equation, hence S^4.

The key formulas for x = (a, b) are:

    N(x)  = N(a) + N(b)
    H(x)  = (2 * (a * star b), N(a) - N(b))
    |H(x)|^2 = N(x)^2.

The unit-quaternion group acts ON THE RIGHT:

    (a, b) ↦ (a*u, b*u),  N(u) = 1.

This distinction matters: quaternion multiplication is not commutative.
The map H is unchanged by this right action.

## Hilbert connections

Hilbert's Sixth Problem (axiomatization of physics): the present
projection is a precise candidate mathematical geometry, not yet a
physical law, an 8D-to-4D dynamical process, or a consequence of the
seven KT axioms.

Hilbert's Eighth Problem (including RH): no conclusion about zeros of
the zeta function is obtained in this module. The purpose of this
geometry is to expose a possible structural bridge for later tests.

Hilbert–Pólya: any proposed spectral interpretation will require an
explicit operator with the appropriate spectral properties. A Hopf
projection by itself supplies no such operator.

No `sorry`, new logical axioms, or RH assumptions are introduced.
Lean compilation remains the validation step.
-/

open scoped Quaternion

namespace KTLean.Riemann

abbrev HQ := ℍ[ℝ]
abbrev QuaternionicPair := HQ × HQ

/-- Sum of the squared quaternion norms: eight real coordinates. -/
noncomputable def quaternionicTotalNorm (x : QuaternionicPair) : ℝ :=
  Quaternion.normSq x.1 + Quaternion.normSq x.2

/-- The quaternion-valued coordinate of the Hopf map. -/
noncomputable def quaternionicHopfVector (x : QuaternionicPair) : HQ :=
  (2 : HQ) * (x.1 * star x.2)

/-- The scalar coordinate of the Hopf map. -/
noncomputable def quaternionicHopfScalar (x : QuaternionicPair) : ℝ :=
  Quaternion.normSq x.1 - Quaternion.normSq x.2

/-- Squared radius of the five-real-coordinate Hopf output. -/
noncomputable def quaternionicHopfRadiusSq (x : QuaternionicPair) : ℝ :=
  Quaternion.normSq (quaternionicHopfVector x) +
    quaternionicHopfScalar x ^ 2

/--
The universal quaternionic Hopf polynomial identity.
This does not depend on a choice of physical interpretation.
-/
theorem quaternionic_hopf_radius_identity (x : QuaternionicPair) :
    quaternionicHopfRadiusSq x = quaternionicTotalNorm x ^ 2 := by
  rcases x with ⟨a, b⟩
  change
    Quaternion.normSq ((2 : HQ) * (a * star b)) +
      (Quaternion.normSq a - Quaternion.normSq b) ^ 2 =
      (Quaternion.normSq a + Quaternion.normSq b) ^ 2
  have htwo : Quaternion.normSq (2 : HQ) = (4 : ℝ) := by
    calc
      Quaternion.normSq (2 : HQ) = (2 : ℝ) ^ 2 :=
        Quaternion.normSq_natCast 2
      _ = 4 := by norm_num
  have hproduct :
      Quaternion.normSq ((2 : HQ) * (a * star b)) =
        4 * (Quaternion.normSq a * Quaternion.normSq b) := by
    rw [Quaternion.normSq.map_mul,
      Quaternion.normSq.map_mul, Quaternion.normSq_star, htwo]
  rw [hproduct]
  ring

/-- The unit sphere in the eight-dimensional quaternion-pair carrier. -/
abbrev QuaternionicS7 :=
  { x : QuaternionicPair // quaternionicTotalNorm x = 1 }

/-- The unit sphere in the five-coordinate output: a four-sphere. -/
abbrev QuaternionicS4 :=
  { y : HQ × ℝ // Quaternion.normSq y.1 + y.2 ^ 2 = 1 }

/-- The quaternionic Hopf projection S^7 → S^4. -/
noncomputable def quaternionicHopf (x : QuaternionicS7) : QuaternionicS4 :=
  ⟨(quaternionicHopfVector x.1, quaternionicHopfScalar x.1), by
    change quaternionicHopfRadiusSq x.1 = 1
    rw [quaternionic_hopf_radius_identity, x.2]
    norm_num⟩

/-- A quaternion with unit quadratic norm. -/
abbrev UnitQuaternion := { u : HQ // Quaternion.normSq u = 1 }

/-- Right action of a unit quaternion on both quaternionic coordinates. -/
noncomputable def quaternionicRightMultiply
    (u : UnitQuaternion) (x : QuaternionicPair) : QuaternionicPair :=
  (x.1 * u.1, x.2 * u.1)

/-- The right action preserves the eight-dimensional quadratic norm. -/
theorem quaternionic_rightMultiply_norm
    (u : UnitQuaternion) (x : QuaternionicPair) :
    quaternionicTotalNorm (quaternionicRightMultiply u x) =
      quaternionicTotalNorm x := by
  rcases x with ⟨a, b⟩
  change Quaternion.normSq (a * u.1) +
      Quaternion.normSq (b * u.1) =
      Quaternion.normSq a + Quaternion.normSq b
  simp only [Quaternion.normSq.map_mul, u.2, mul_one]

/-- The right action restricts to normalized quaternionic pairs. -/
noncomputable def quaternionicRightMultiplyS7
    (u : UnitQuaternion) (x : QuaternionicS7) : QuaternionicS7 :=
  ⟨quaternionicRightMultiply u x.1, by
    rw [quaternionic_rightMultiply_norm, x.2]⟩

/-- A unit quaternion multiplied by its conjugate is the identity. -/
theorem unitQuaternion_mul_star (u : UnitQuaternion) :
    u.1 * star u.1 = (1 : HQ) := by
  rw [Quaternion.self_mul_star, u.2]
  norm_num

/-- The quaternion-valued Hopf coordinate is right-phase invariant. -/
theorem quaternionic_vector_right_invariant
    (u : UnitQuaternion) (x : QuaternionicPair) :
    quaternionicHopfVector (quaternionicRightMultiply u x) =
      quaternionicHopfVector x := by
  rcases x with ⟨a, b⟩
  change
    (2 : HQ) * ((a * u.1) * star (b * u.1)) =
      (2 : HQ) * (a * star b)
  calc
    (2 : HQ) * ((a * u.1) * star (b * u.1)) =
        (2 : HQ) * (a * ((u.1 * star u.1) * star b)) := by
          rw [star_mul]
          simp only [mul_assoc]
    _ = (2 : HQ) * (a * star b) := by
          rw [unitQuaternion_mul_star]
          simp

/-- The real-valued Hopf coordinate is right-phase invariant. -/
theorem quaternionic_scalar_right_invariant
    (u : UnitQuaternion) (x : QuaternionicPair) :
    quaternionicHopfScalar (quaternionicRightMultiply u x) =
      quaternionicHopfScalar x := by
  rcases x with ⟨a, b⟩
  change Quaternion.normSq (a * u.1) -
      Quaternion.normSq (b * u.1) =
      Quaternion.normSq a - Quaternion.normSq b
  simp only [Quaternion.normSq.map_mul, u.2, mul_one]

/-- The normalized Hopf projection forgets the common right phase. -/
theorem quaternionic_hopf_right_invariant
    (u : UnitQuaternion) (x : QuaternionicS7) :
    quaternionicHopf (quaternionicRightMultiplyS7 u x) =
      quaternionicHopf x := by
  apply Subtype.ext
  apply Prod.ext
  · exact quaternionic_vector_right_invariant u x.1
  · exact quaternionic_scalar_right_invariant u x.1

/-- The unit quaternions multiply to another unit quaternion. -/
noncomputable def unitQuaternionProduct (u v : UnitQuaternion) : UnitQuaternion :=
  ⟨u.1 * v.1, by
    rw [Quaternion.normSq.map_mul, u.2, v.2]
    norm_num⟩

/-- Successive right-phase operations respect quaternion multiplication order. -/
theorem quaternionic_right_action_composes
    (u v : UnitQuaternion) (x : QuaternionicPair) :
    quaternionicRightMultiply v (quaternionicRightMultiply u x) =
      quaternionicRightMultiply (unitQuaternionProduct u v) x := by
  rcases x with ⟨a, b⟩
  apply Prod.ext <;>
    simp [quaternionicRightMultiply, unitQuaternionProduct, mul_assoc]

end KTLean.Riemann

#print axioms KTLean.Riemann.quaternionic_hopf_radius_identity
#print axioms KTLean.Riemann.quaternionic_rightMultiply_norm
#print axioms KTLean.Riemann.unitQuaternion_mul_star
#print axioms KTLean.Riemann.quaternionic_vector_right_invariant
#print axioms KTLean.Riemann.quaternionic_scalar_right_invariant
#print axioms KTLean.Riemann.quaternionic_hopf_right_invariant
#print axioms KTLean.Riemann.quaternionic_right_action_composes
