import KTLean.Riemann.ArithmeticSymmetryObstruction
import Mathlib.Tactic

/-!
# Arithmetic Refinement Uniqueness

Formal status: conditional uniqueness within the four-element odd-unit group.

A route respecting multiplication and insensitive to the discarded
high-order mod-8 bit must be either trivial or the low-coordinate route.
Demanding a nontrivial route therefore singles out the low coordinate.

Reduction-mod-4 compatibility is an *additional arithmetic hypothesis*.
This theorem does not derive that hypothesis from KT's canonical axioms,
and does not establish an 8D-to-4D physical projection or RH.
-/

namespace KTLean.Riemann

/-- A phase route descends from odd residues mod 8 to odd residues mod 4. -/
def ReductionCompatible (r : BitPhase → RouteBlock) : Prop :=
  ∀ p q : BitPhase,
    encodePhase p % 4 = encodePhase q % 4 → r p = r q

/-- The low coordinate is compatible with reduction modulo four. -/
theorem low_phase_reduction_compatible :
    ReductionCompatible lowPhaseRoute := by
  intro p q h
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  cases a <;> cases b <;>
    cases c <;> cases d <;>
    simp_all [encodePhase, phaseCode,
      lowPhaseRoute, bitBlock]

/-- The high coordinate is not compatible with reduction modulo four. -/
theorem high_phase_reduction_incompatible :
    ¬ ReductionCompatible highPhaseRoute := by
  intro h
  have heq :
      highPhaseRoute (false, false) =
      highPhaseRoute (false, true) :=
    h (false, false) (false, true) (by decide)
  exact (by decide :
    highPhaseRoute (false, false) ≠
    highPhaseRoute (false, true)) heq

/-- Any multiplication-compatible, mod-4-compatible route is either
    constant at the identity block or precisely the low-coordinate route. -/
theorem reduction_compatible_route_classification
    (r : BitPhase → RouteBlock)
    (hmul : IsPhaseRouteHom r)
    (hmod4 : ReductionCompatible r) :
    r = (fun _ => CayleyDicksonQuaternion.Block.first) ∨
      r = lowPhaseRoute := by
  have he :
      r (false, false) = CayleyDicksonQuaternion.Block.first := by
    have h := hmul (false, false) (false, false)
    change r (false, false) =
      CayleyDicksonQuaternion.cdRoute
        (r (false, false)) (r (false, false)) at h
    cases hr : r (false, false) with
    | first => rfl
    | second =>
        simp [hr, CayleyDicksonQuaternion.cdRoute] at h
  have hb :
      r (false, true) = CayleyDicksonQuaternion.Block.first := by
    have h := hmod4 (false, true) (false, false) (by decide)
    exact h.trans he
  have ht : r (true, true) = r (true, false) :=
    hmod4 (true, true) (true, false) (by decide)
  cases hk : r (true, false) with
  | first =>
      left
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b
      · exact he
      · exact hb
      · exact hk
      · exact ht.trans hk
  | second =>
      right
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b
      · simpa [lowPhaseRoute, bitBlock] using he
      · simpa [lowPhaseRoute, bitBlock] using hb
      · simpa [lowPhaseRoute, bitBlock] using hk
      · simpa [lowPhaseRoute, bitBlock] using ht.trans hk

/-- A nontrivial route compatible with multiplication and mod-4 reduction
    must be the low-coordinate routing map. -/
theorem nontrivial_reduction_route_unique
    (r : BitPhase → RouteBlock)
    (hmul : IsPhaseRouteHom r)
    (hmod4 : ReductionCompatible r)
    (hnontrivial : ∃ p : BitPhase,
      r p = CayleyDicksonQuaternion.Block.second) :
    r = lowPhaseRoute := by
  rcases reduction_compatible_route_classification r hmul hmod4 with
    htrivial | hlow
  · rcases hnontrivial with ⟨p, hp⟩
    rw [htrivial] at hp
    cases hp
  · exact hlow

/-- A concrete nontriviality witness for the low-coordinate route. -/
theorem low_phase_route_nontrivial :
    ∃ p : BitPhase,
      lowPhaseRoute p = CayleyDicksonQuaternion.Block.second := by
  exact ⟨(true, false), rfl⟩

end KTLean.Riemann

#print axioms KTLean.Riemann.low_phase_reduction_compatible
#print axioms KTLean.Riemann.high_phase_reduction_incompatible
#print axioms KTLean.Riemann.reduction_compatible_route_classification
#print axioms KTLean.Riemann.nontrivial_reduction_route_unique
#print axioms KTLean.Riemann.low_phase_route_nontrivial
