import KTLean.Riemann.QuaternionicHopfEscrow

/-!
# Module 21 — Quaternionic Hopf Escrow Transition Cocycle

Formal status: exact algebraic compatibility of reference-frame changes
inside each quaternionic Hopf fiber, building on certified Modules 17–20.

A point of S^7 carries a visible Hopf image in S^4 and a right-unit-
quaternion coordinate RELATIVE TO A CHOSEN ANCHOR. Module 20 constructed
an equivalence between an anchored fiber and the unit quaternions.

This module verifies the consistency of those coordinates:

  (1) changing an anchor to itself does nothing;
  (2) changing x -> y -> z equals changing x -> z;
  (3) changing x -> y -> x restores the coordinate;
  (4) for the anchor y = x*u0, the new escrow is star(u0)*u;
  (5) ordered quaternionic phase changes obey their cocycle law.

Caveat: these are fiberwise, set-level equivalences. In particular, they
DO NOT provide local continuous sections, transition-function continuity,
a globally continuous trivialization S^7 ≃ S^4 × S^3, or an arithmetic
spectral operator. A future local-chart theorem must add topology.

Hilbert's Sixth Problem: the distinction between gauge coordinate and
visible output may aid a geometric physical axiom system, but is not
itself a law of nature.

Hilbert's Eighth Problem (including RH): no condition on zeta zeros follows
from the present quaternionic cocycle law. An arithmetic-to-analytic
bridge remains an explicit, independent research obligation.

Hilbert–Pólya: no self-adjoint operator or identification of spectral
points with zeta zero ordinates is constructed here.

No new axioms, no `sorry`, and no claim of RH proof.
-/

open scoped Quaternion

namespace KTLean.Riemann

/-- The escrow coordinate after the anchor changes by u0 on the right.
    Quaternion multiplication ORDER MATTERS. -/
noncomputable def escrowPhaseTransition
    (u0 u : UnitQuaternion) : UnitQuaternion :=
  unitQuaternionProduct (quaternionUnitStar u0) u

/-- Quaternion conjugation reverses multiplication order. -/
theorem quaternionUnit_star_product_rev
    (u v : UnitQuaternion) :
    quaternionUnitStar (unitQuaternionProduct u v) =
      unitQuaternionProduct (quaternionUnitStar v) (quaternionUnitStar u) := by
  apply Subtype.ext
  change star (u.1 * v.1) = star v.1 * star u.1
  exact star_mul u.1 v.1

/-- Conjugation is an involution on unit-quaternion labels. -/
theorem quaternionUnit_star_star (u : UnitQuaternion) :
    quaternionUnitStar (quaternionUnitStar u) = u := by
  apply Subtype.ext
  change star (star u.1) = u.1
  exact star_star u.1

/-- Consecutive changes x -> x*u0 -> x*(u0*u1) transform escrow
    as u1^{-1}*(u0^{-1}*u) = (u0*u1)^{-1}*u. -/
theorem escrow_phase_transition_cocycle
    (u0 u1 u : UnitQuaternion) :
    escrowPhaseTransition u1 (escrowPhaseTransition u0 u) =
      escrowPhaseTransition (unitQuaternionProduct u0 u1) u := by
  change unitQuaternionProduct (quaternionUnitStar u1)
      (unitQuaternionProduct (quaternionUnitStar u0) u) =
    unitQuaternionProduct
      (quaternionUnitStar (unitQuaternionProduct u0 u1)) u
  calc
    unitQuaternionProduct (quaternionUnitStar u1)
        (unitQuaternionProduct (quaternionUnitStar u0) u) =
      unitQuaternionProduct
        (unitQuaternionProduct (quaternionUnitStar u1)
          (quaternionUnitStar u0)) u :=
      (quaternionUnit_product_assoc _ _ _).symm
    _ = unitQuaternionProduct
        (quaternionUnitStar (unitQuaternionProduct u0 u1)) u := by
      rw [quaternionUnit_star_product_rev]

/-- Changing the anchor and then reversing that change recovers escrow. -/
theorem escrow_phase_transition_reversible
    (u0 u : UnitQuaternion) :
    escrowPhaseTransition (quaternionUnitStar u0)
      (escrowPhaseTransition u0 u) = u := by
  change unitQuaternionProduct (quaternionUnitStar (quaternionUnitStar u0))
      (unitQuaternionProduct (quaternionUnitStar u0) u) = u
  rw [quaternionUnit_star_star]
  rw [← quaternionUnit_product_assoc]
  rw [quaternionUnit_product_star]
  exact quaternionUnit_one_product u

/-- Reanchored reconstruction represents precisely the same complete
    state, with the two fiber types identified by their Hopf output. -/
theorem escrow_coordinate_change_reconstruction
    (x y : QuaternionicS7)
    (hxy : quaternionicHopf x = quaternionicHopf y)
    (u : UnitQuaternion) :
    fiberFromEscrow y ((escrowCoordinateChange x y hxy) u) =
      (changeFiberAnchor x y hxy) (fiberFromEscrow x u) := by
  change
    fiberFromEscrow y
        (escrowOfFiber y
          ((changeFiberAnchor x y hxy) (fiberFromEscrow x u))) =
      (changeFiberAnchor x y hxy) (fiberFromEscrow x u)
  exact fiberFromEscrow_escrowOfFiber y _

/-- The coordinate change from an anchor to itself is identity. -/
theorem escrow_coordinate_change_identity (x : QuaternionicS7) :
    escrowCoordinateChange x x rfl = Equiv.refl UnitQuaternion := by
  apply Equiv.ext
  intro u
  apply (anchoredFiberEquiv x).injective
  change fiberFromEscrow x ((escrowCoordinateChange x x rfl) u) =
    fiberFromEscrow x u
  rw [escrow_coordinate_change_reconstruction]
  apply Subtype.ext
  rfl

/-- Transition x -> y -> x is exactly reversible on every escrow value. -/
theorem escrow_coordinate_change_roundtrip
    (x y : QuaternionicS7)
    (hxy : quaternionicHopf x = quaternionicHopf y)
    (u : UnitQuaternion) :
    (escrowCoordinateChange y x hxy.symm)
        ((escrowCoordinateChange x y hxy) u) = u := by
  apply (anchoredFiberEquiv x).injective
  change fiberFromEscrow x
      ((escrowCoordinateChange y x hxy.symm)
        ((escrowCoordinateChange x y hxy) u)) = fiberFromEscrow x u
  rw [escrow_coordinate_change_reconstruction y x hxy.symm]
  rw [escrow_coordinate_change_reconstruction x y hxy]
  apply Subtype.ext
  rfl

/-- The exact cocycle: x -> y -> z is the same coordinate transformation
    as x -> z, when all three states have the same visible Hopf image. -/
theorem escrow_coordinate_change_cocycle
    (x y z : QuaternionicS7)
    (hxy : quaternionicHopf x = quaternionicHopf y)
    (hyz : quaternionicHopf y = quaternionicHopf z) :
    escrowCoordinateChange x z (hxy.trans hyz) =
      (escrowCoordinateChange x y hxy).trans
        (escrowCoordinateChange y z hyz) := by
  apply Equiv.ext
  intro u
  change
    (escrowCoordinateChange x z (hxy.trans hyz)) u =
      (escrowCoordinateChange y z hyz)
        ((escrowCoordinateChange x y hxy) u)
  apply (anchoredFiberEquiv z).injective
  change fiberFromEscrow z
      ((escrowCoordinateChange x z (hxy.trans hyz)) u) =
    fiberFromEscrow z
      ((escrowCoordinateChange y z hyz)
        ((escrowCoordinateChange x y hxy) u))
  rw [escrow_coordinate_change_reconstruction x z (hxy.trans hyz)]
  rw [escrow_coordinate_change_reconstruction y z hyz]
  rw [escrow_coordinate_change_reconstruction x y hxy]
  apply Subtype.ext
  rfl

/-- Changing a coordinate preserves the reconstructed point of S^7. -/
theorem escrow_coordinate_change_action
    (x y : QuaternionicS7)
    (hxy : quaternionicHopf x = quaternionicHopf y)
    (u : UnitQuaternion) :
    quaternionicRightMultiplyS7 ((escrowCoordinateChange x y hxy) u) y =
      quaternionicRightMultiplyS7 u x := by
  have hv := congrArg
    (fun z : QuaternionicHopfFiber y => z.1)
    (escrow_coordinate_change_reconstruction x y hxy u)
  change
    quaternionicRightMultiplyS7 ((escrowCoordinateChange x y hxy) u) y =
      quaternionicRightMultiplyS7 u x at hv
  exact hv

/-- The abstract fiber equivalence agrees EXACTLY with the explicit
    ordered quaternion formula u_new = star(u0)*u from Module 20. -/
theorem escrow_coordinate_change_explicit
    (x : QuaternionicS7)
    (u0 u : UnitQuaternion) :
    (escrowCoordinateChange x (quaternionicRightMultiplyS7 u0 x)
      (quaternionic_hopf_right_invariant u0 x).symm) u =
      escrowPhaseTransition u0 u := by
  apply quaternionic_right_action_injective
    (quaternionicRightMultiplyS7 u0 x)
  calc
    quaternionicRightMultiplyS7
      ((escrowCoordinateChange x (quaternionicRightMultiplyS7 u0 x)
        (quaternionic_hopf_right_invariant u0 x).symm) u)
      (quaternionicRightMultiplyS7 u0 x) =
        quaternionicRightMultiplyS7 u x :=
      escrow_coordinate_change_action x _ _ u
    _ = quaternionicRightMultiplyS7 (escrowPhaseTransition u0 u)
          (quaternionicRightMultiplyS7 u0 x) :=
      (anchor_transition_inverse_formula x u0 u).symm

end KTLean.Riemann

#print axioms KTLean.Riemann.quaternionUnit_star_product_rev
#print axioms KTLean.Riemann.quaternionUnit_star_star
#print axioms KTLean.Riemann.escrow_phase_transition_cocycle
#print axioms KTLean.Riemann.escrow_phase_transition_reversible
#print axioms KTLean.Riemann.escrow_coordinate_change_reconstruction
#print axioms KTLean.Riemann.escrow_coordinate_change_identity
#print axioms KTLean.Riemann.escrow_coordinate_change_roundtrip
#print axioms KTLean.Riemann.escrow_coordinate_change_cocycle
#print axioms KTLean.Riemann.escrow_coordinate_change_action
#print axioms KTLean.Riemann.escrow_coordinate_change_explicit
