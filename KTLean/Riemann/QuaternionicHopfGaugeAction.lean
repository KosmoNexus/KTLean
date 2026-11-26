import KTLean.Riemann.QuaternionicHopfProjection

/-!
# Module 18 — Quaternionic Hopf Gauge Action

Formal status: algebraic group-action identities and concrete silent motion.

A normalized quaternionic pair represents a point of S^7. Unit quaternions
act on the RIGHT of both coordinates. Module 17 proved that the resulting
Hopf output in S^4 is unchanged.

This module checks the algebraic structure of those transformations:

* unit-quaternion identity, multiplication, conjugate inverse;
* a reversible action on normalized quaternionic pairs;
* invariance under an arbitrary finite action history;
* an explicit nonidentity gauge transformation invisible on S^4.

## Hilbert connections

Hilbert's Sixth Problem: these are precisely specified and reversible
geometric transformations, but no claim that they are physical laws is made.

Hilbert's Eighth Problem: these identities do not imply RH. We will need
an independently derived arithmetic-to-analytic theorem.

Hilbert–Pólya: a gauge-invariant projection is not a self-adjoint spectral
operator. No candidate operator or spectrum is asserted here.

The converse (every pair with the same Hopf output belongs to the same
unit-quaternion orbit) is intentionally reserved for the fiber module.
-/

open scoped Quaternion

namespace KTLean.Riemann

/-- The multiplicative identity in the unit-quaternion carrier. -/
noncomputable def quaternionUnitOne : UnitQuaternion :=
  ⟨(1 : HQ), by norm_num [Quaternion.normSq_def']⟩

/-- Quaternion conjugation gives a unit quaternion. -/
noncomputable def quaternionUnitStar (u : UnitQuaternion) : UnitQuaternion :=
  ⟨star u.1, by rw [Quaternion.normSq_star, u.2]⟩

/-- Product is associative at the level of unit-quaternion labels. -/
theorem quaternionUnit_product_assoc (u v w : UnitQuaternion) :
    unitQuaternionProduct (unitQuaternionProduct u v) w =
      unitQuaternionProduct u (unitQuaternionProduct v w) := by
  apply Subtype.ext
  change (u.1 * v.1) * w.1 = u.1 * (v.1 * w.1)
  exact mul_assoc u.1 v.1 w.1

/-- Identity acts on the left of a unit-quaternion label. -/
theorem quaternionUnit_one_product (u : UnitQuaternion) :
    unitQuaternionProduct quaternionUnitOne u = u := by
  apply Subtype.ext
  change (1 : HQ) * u.1 = u.1
  exact one_mul u.1

/-- Identity acts on the right of a unit-quaternion label. -/
theorem quaternionUnit_product_one (u : UnitQuaternion) :
    unitQuaternionProduct u quaternionUnitOne = u := by
  apply Subtype.ext
  change u.1 * (1 : HQ) = u.1
  exact mul_one u.1

/-- Right multiplication by the conjugate yields the identity label. -/
theorem quaternionUnit_product_star (u : UnitQuaternion) :
    unitQuaternionProduct u (quaternionUnitStar u) = quaternionUnitOne := by
  apply Subtype.ext
  change u.1 * star u.1 = (1 : HQ)
  exact unitQuaternion_mul_star u

/-- Left multiplication by the conjugate yields the identity label. -/
theorem quaternionUnit_star_product (u : UnitQuaternion) :
    unitQuaternionProduct (quaternionUnitStar u) u = quaternionUnitOne := by
  apply Subtype.ext
  change star u.1 * u.1 = (1 : HQ)
  rw [Quaternion.star_mul_self, u.2]
  norm_num

/-- The identity label leaves every normalized state unchanged. -/
theorem quaternionic_right_action_identity (x : QuaternionicS7) :
    quaternionicRightMultiplyS7 quaternionUnitOne x = x := by
  apply Subtype.ext
  change (x.1.1 * (1 : HQ), x.1.2 * (1 : HQ)) = x.1
  rcases x.1 with ⟨a, b⟩
  simp

/-- Acting successively by u and then v equals action by u*v.
    The order matters because the quaternion group is noncommutative. -/
theorem quaternionic_right_action_composesS7
    (u v : UnitQuaternion) (x : QuaternionicS7) :
    quaternionicRightMultiplyS7 v
      (quaternionicRightMultiplyS7 u x) =
    quaternionicRightMultiplyS7 (unitQuaternionProduct u v) x := by
  apply Subtype.ext
  change quaternionicRightMultiply v
      (quaternionicRightMultiply u x.1) =
    quaternionicRightMultiply (unitQuaternionProduct u v) x.1
  exact quaternionic_right_action_composes u v x.1

/-- Acting by a phase and then its conjugate recovers the full state. -/
theorem quaternionic_right_action_left_inverse
    (u : UnitQuaternion) (x : QuaternionicS7) :
    quaternionicRightMultiplyS7 (quaternionUnitStar u)
      (quaternionicRightMultiplyS7 u x) = x := by
  calc
    quaternionicRightMultiplyS7 (quaternionUnitStar u)
        (quaternionicRightMultiplyS7 u x) =
      quaternionicRightMultiplyS7
        (unitQuaternionProduct u (quaternionUnitStar u)) x :=
      quaternionic_right_action_composesS7 u (quaternionUnitStar u) x
    _ = quaternionicRightMultiplyS7 quaternionUnitOne x := by
      rw [quaternionUnit_product_star]
    _ = x := quaternionic_right_action_identity x

/-- Acting by the conjugate and then the phase also recovers the state. -/
theorem quaternionic_right_action_right_inverse
    (u : UnitQuaternion) (x : QuaternionicS7) :
    quaternionicRightMultiplyS7 u
      (quaternionicRightMultiplyS7 (quaternionUnitStar u) x) = x := by
  calc
    quaternionicRightMultiplyS7 u
        (quaternionicRightMultiplyS7 (quaternionUnitStar u) x) =
      quaternionicRightMultiplyS7
        (unitQuaternionProduct (quaternionUnitStar u) u) x :=
      quaternionic_right_action_composesS7 (quaternionUnitStar u) u x
    _ = quaternionicRightMultiplyS7 quaternionUnitOne x := by
      rw [quaternionUnit_star_product]
    _ = x := quaternionic_right_action_identity x

/-- Each unit quaternion acts as a bijection on S^7. -/
noncomputable def quaternionicGaugeEquiv
    (u : UnitQuaternion) : QuaternionicS7 ≃ QuaternionicS7 where
  toFun := quaternionicRightMultiplyS7 u
  invFun := quaternionicRightMultiplyS7 (quaternionUnitStar u)
  left_inv := quaternionic_right_action_left_inverse u
  right_inv := quaternionic_right_action_right_inverse u

/-- An arbitrary finite history of right quaternionic gauge actions. -/
noncomputable def quaternionicGaugeHistory :
    List UnitQuaternion → QuaternionicS7 → QuaternionicS7
  | [], x => x
  | u :: rest, x =>
      quaternionicGaugeHistory rest (quaternionicRightMultiplyS7 u x)

/-- Every finite gauge history has the same visible Hopf output. -/
theorem quaternionic_gauge_history_invariant
    (steps : List UnitQuaternion) (x : QuaternionicS7) :
    quaternionicHopf (quaternionicGaugeHistory steps x) =
      quaternionicHopf x := by
  induction steps generalizing x with
  | nil => rfl
  | cons u rest ih =>
      change quaternionicHopf
          (quaternionicGaugeHistory rest (quaternionicRightMultiplyS7 u x)) =
        quaternionicHopf x
      calc
        quaternionicHopf
            (quaternionicGaugeHistory rest (quaternionicRightMultiplyS7 u x)) =
          quaternionicHopf (quaternionicRightMultiplyS7 u x) := ih _
        _ = quaternionicHopf x := quaternionic_hopf_right_invariant u x

/-- The unit quaternion -1 is a concrete nonidentity phase. -/
noncomputable def quaternionUnitMinus : UnitQuaternion :=
  ⟨(-1 : HQ), by norm_num [Quaternion.normSq_def']⟩

/-- The minus-one unit quaternion squares to the identity label. -/
theorem quaternionUnit_minus_square :
    unitQuaternionProduct quaternionUnitMinus quaternionUnitMinus =
      quaternionUnitOne := by
  apply Subtype.ext
  change (-1 : HQ) * (-1 : HQ) = (1 : HQ)
  norm_num

/-- Two explicit antipodal points in S^7. -/
noncomputable def quaternionNorth : QuaternionicS7 :=
  ⟨((1 : HQ), (0 : HQ)), by
    norm_num [quaternionicTotalNorm, Quaternion.normSq_def']⟩

noncomputable def quaternionAntipode : QuaternionicS7 :=
  ⟨((-1 : HQ), (0 : HQ)), by
    norm_num [quaternionicTotalNorm, Quaternion.normSq_def']⟩

/-- The minus-one phase maps the north state to its antipode. -/
theorem quaternionic_minus_moves_north :
    quaternionicRightMultiplyS7 quaternionUnitMinus quaternionNorth =
      quaternionAntipode := by
  apply Subtype.ext
  change ((1 : HQ) * (-1 : HQ), (0 : HQ) * (-1 : HQ)) =
    ((-1 : HQ), (0 : HQ))
  simp

/-- The two antipodal complete states are genuinely distinct. -/
theorem quaternionic_north_antipode_distinct :
    quaternionNorth ≠ quaternionAntipode := by
  intro h
  have hre := congrArg (fun z : QuaternionicS7 => z.1.1.re) h
  norm_num [quaternionNorth, quaternionAntipode] at hre

/-- A reversible gauge action can be invisible and nonidentity. -/
theorem quaternionic_reversible_silent_motion :
    ∃ step : QuaternionicS7 → QuaternionicS7,
      (∀ x, step (step x) = x) ∧
      (∀ x, quaternionicHopf (step x) = quaternionicHopf x) ∧
      (∃ x, step x ≠ x) := by
  refine ⟨quaternionicRightMultiplyS7 quaternionUnitMinus, ?_, ?_, ?_⟩
  · intro x
    calc
      quaternionicRightMultiplyS7 quaternionUnitMinus
          (quaternionicRightMultiplyS7 quaternionUnitMinus x) =
        quaternionicRightMultiplyS7
          (unitQuaternionProduct quaternionUnitMinus quaternionUnitMinus) x :=
        quaternionic_right_action_composesS7 _ _ x
      _ = quaternionicRightMultiplyS7 quaternionUnitOne x := by
        rw [quaternionUnit_minus_square]
      _ = x := quaternionic_right_action_identity x
  · exact quaternionic_hopf_right_invariant quaternionUnitMinus
  · refine ⟨quaternionNorth, ?_⟩
    rw [quaternionic_minus_moves_north]
    exact quaternionic_north_antipode_distinct.symm

end KTLean.Riemann

#print axioms KTLean.Riemann.quaternionUnit_product_assoc
#print axioms KTLean.Riemann.quaternionUnit_one_product
#print axioms KTLean.Riemann.quaternionUnit_product_one
#print axioms KTLean.Riemann.quaternionUnit_product_star
#print axioms KTLean.Riemann.quaternionUnit_star_product
#print axioms KTLean.Riemann.quaternionic_right_action_identity
#print axioms KTLean.Riemann.quaternionic_right_action_composesS7
#print axioms KTLean.Riemann.quaternionic_right_action_left_inverse
#print axioms KTLean.Riemann.quaternionic_right_action_right_inverse
#print axioms KTLean.Riemann.quaternionic_gauge_history_invariant
#print axioms KTLean.Riemann.quaternionUnit_minus_square
#print axioms KTLean.Riemann.quaternionic_minus_moves_north
#print axioms KTLean.Riemann.quaternionic_north_antipode_distinct
#print axioms KTLean.Riemann.quaternionic_reversible_silent_motion
