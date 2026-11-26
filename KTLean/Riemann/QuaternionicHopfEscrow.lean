import KTLean.Riemann.QuaternionicHopfFibers

/-!
# Module 20 — Quaternionic Hopf Fiber Escrow

Formal status: exact, ANCHOR-RELATIVE reconstruction on one Hopf fiber.

Module 19 proved that two normalized quaternionic pairs have the same
Hopf output if and only if they differ by a unique common RIGHT action
of a unit quaternion. We turn that statement into a pair of explicit
inverse maps:

    unit-quaternion escrow  <->  complete state in the fiber of x.

The reference state x is part of the setup. The escrow coordinate of a
complete state depends on that choice. Changing the reference state
changes its quaternionic escrow coordinate by an ordered group product.

This is a fiberwise equivalence of types. It is NOT a continuous global
trivialization of the Hopf fibration S^3 -> S^7 -> S^4, and it does not
claim a continuous section of S^7 -> S^4. In fact the quaternionic Hopf
bundle is topologically nontrivial. A set-theoretic choice of anchors is
not the same thing as a globally continuous physical coordinate system.

## Hilbert connections — research context, not proof premises

Hilbert's Sixth Problem: separating a projected observation from a
recoverable internal gauge coordinate may be relevant to axiomatizing
physical descriptions, but no physical interpretation is proved here.

Hilbert's Eighth Problem: these are geometric reconstruction theorems;
none restricts the zeta function or proves RH.

Hilbert–Polya: an exact gauge-quotient description does not itself yield
a self-adjoint operator or an arithmetic spectrum. Those constructions
remain separate research obligations.

No new axioms or RH assumptions are introduced. Audit with `#print axioms`.
-/

namespace KTLean.Riemann

/-- Complete normalized states with the SAME visible Hopf value as x. -/
abbrev QuaternionicHopfFiber (x : QuaternionicS7) : Type :=
  { y : QuaternionicS7 // quaternionicHopf y = quaternionicHopf x }

/-- Reconstruct a complete state in x's fiber from a unit-quaternion
    escrow coordinate, acting on the RIGHT of both quaternion blocks. -/
noncomputable def fiberFromEscrow
    (x : QuaternionicS7) (u : UnitQuaternion) :
    QuaternionicHopfFiber x :=
  ⟨quaternionicRightMultiplyS7 u x,
    quaternionic_hopf_right_invariant u x⟩

/-- Extract the UNIQUE right-phase coordinate of a state in x's fiber.
    This uses the existence-and-uniqueness theorem from Module 19. -/
noncomputable def escrowOfFiber
    (x : QuaternionicS7) (y : QuaternionicHopfFiber x) :
    UnitQuaternion :=
  Classical.choose
    (quaternionic_unique_phase_between x y.1 y.2.symm)

/-- Reconstruction after extracting escrow recovers the exact state. -/
theorem fiberFromEscrow_escrowOfFiber
    (x : QuaternionicS7) (y : QuaternionicHopfFiber x) :
    fiberFromEscrow x (escrowOfFiber x y) = y := by
  apply Subtype.ext
  exact (Classical.choose_spec
    (quaternionic_unique_phase_between x y.1 y.2.symm)).1

/-- Extracting escrow after reconstructing a state recovers its label. -/
theorem escrowOfFiber_fiberFromEscrow
    (x : QuaternionicS7) (u : UnitQuaternion) :
    escrowOfFiber x (fiberFromEscrow x u) = u := by
  apply quaternionic_right_action_injective x
  have h := congrArg
    (fun z : QuaternionicHopfFiber x => z.1)
    (fiberFromEscrow_escrowOfFiber x (fiberFromEscrow x u))
  exact h

/-- Each fiber, WHEN ANCHORED at x, is in bijection with unit
    quaternions; no global or continuous choice of anchors is asserted. -/
noncomputable def anchoredFiberEquiv (x : QuaternionicS7) :
    UnitQuaternion ≃ QuaternionicHopfFiber x where
  toFun := fiberFromEscrow x
  invFun := escrowOfFiber x
  left_inv := escrowOfFiber_fiberFromEscrow x
  right_inv := fiberFromEscrow_escrowOfFiber x

/-- The chosen escrow coordinate is the unique coordinate yielding y. -/
theorem anchored_escrow_unique
    (x : QuaternionicS7) (y : QuaternionicHopfFiber x)
    (u : UnitQuaternion)
    (hu : fiberFromEscrow x u = y) :
    u = escrowOfFiber x y := by
  rw [← hu]
  exact (escrowOfFiber_fiberFromEscrow x u).symm

/-- An anchored fiber reconstruction is bijective. -/
theorem anchored_fiber_reconstruction_bijective
    (x : QuaternionicS7) :
    Function.Bijective (fiberFromEscrow x) := by
  exact (anchoredFiberEquiv x).bijective

/-! ## Transition functions for a change of fiber anchor -/

/-- A reference state x may be replaced by y with the same Hopf value.
    Their dependent fibers have the same underlying complete states. -/
def changeFiberAnchor
    (x y : QuaternionicS7)
    (hxy : quaternionicHopf x = quaternionicHopf y) :
    QuaternionicHopfFiber x ≃ QuaternionicHopfFiber y where
  toFun := fun z => ⟨z.1, z.2.trans hxy⟩
  invFun := fun z => ⟨z.1, z.2.trans hxy.symm⟩
  left_inv := by
    intro z
    apply Subtype.ext
    rfl
  right_inv := by
    intro z
    apply Subtype.ext
    rfl

/-- A change of anchor induces an exact change of escrow coordinates.
    The equivalence makes no continuity claim. -/
noncomputable def escrowCoordinateChange
    (x y : QuaternionicS7)
    (hxy : quaternionicHopf x = quaternionicHopf y) :
    UnitQuaternion ≃ UnitQuaternion :=
  ((anchoredFiberEquiv x).trans (changeFiberAnchor x y hxy)).trans
    (anchoredFiberEquiv y).symm

/-- If y = x*u0, then acting on y by v is the same as acting on x
    by u0*v. ORDER MATTERS: quaternions need not commute. -/
theorem anchor_transition_order
    (x : QuaternionicS7) (u0 v : UnitQuaternion) :
    quaternionicRightMultiplyS7 v
        (quaternionicRightMultiplyS7 u0 x) =
      quaternionicRightMultiplyS7 (unitQuaternionProduct u0 v) x := by
  exact quaternionic_right_action_composesS7 u0 v x

/-- To represent the old coordinate u relative to the new anchor x*u0,
    apply u0's quaternion-conjugate inverse ON THE LEFT of u. -/
theorem anchor_transition_inverse_formula
    (x : QuaternionicS7) (u0 u : UnitQuaternion) :
    quaternionicRightMultiplyS7
        (unitQuaternionProduct (quaternionUnitStar u0) u)
        (quaternionicRightMultiplyS7 u0 x) =
      quaternionicRightMultiplyS7 u x := by
  calc
    quaternionicRightMultiplyS7
        (unitQuaternionProduct (quaternionUnitStar u0) u)
        (quaternionicRightMultiplyS7 u0 x) =
      quaternionicRightMultiplyS7
        (unitQuaternionProduct u0
          (unitQuaternionProduct (quaternionUnitStar u0) u)) x :=
      quaternionic_right_action_composesS7 u0 _ x
    _ = quaternionicRightMultiplyS7
        (unitQuaternionProduct
          (unitQuaternionProduct u0 (quaternionUnitStar u0)) u) x := by
      rw [quaternionUnit_product_assoc]
    _ = quaternionicRightMultiplyS7
        (unitQuaternionProduct quaternionUnitOne u) x := by
      rw [quaternionUnit_product_star]
    _ = quaternionicRightMultiplyS7 u x := by
      rw [quaternionUnit_one_product]

/-- The transition coefficient above is unique: no other unit quaternion
    acting on the reanchored state reconstructs the same complete state. -/
theorem anchor_transition_inverse_unique
    (x : QuaternionicS7) (u0 u v : UnitQuaternion)
    (hv : quaternionicRightMultiplyS7 v
        (quaternionicRightMultiplyS7 u0 x) =
      quaternionicRightMultiplyS7 u x) :
    v = unitQuaternionProduct (quaternionUnitStar u0) u := by
  apply quaternionic_right_action_injective
    (quaternionicRightMultiplyS7 u0 x)
  calc
    quaternionicRightMultiplyS7 v
        (quaternionicRightMultiplyS7 u0 x) =
      quaternionicRightMultiplyS7 u x := hv
    _ = quaternionicRightMultiplyS7
        (unitQuaternionProduct (quaternionUnitStar u0) u)
        (quaternionicRightMultiplyS7 u0 x) :=
      (anchor_transition_inverse_formula x u0 u).symm

/-- Every pair of anchors on one fiber has a UNIQUE transition
    coefficient for any chosen escrow coordinate. -/
theorem anchors_have_unique_transition
    (x y : QuaternionicS7)
    (hxy : quaternionicHopf x = quaternionicHopf y)
    (u : UnitQuaternion) :
    ∃! v : UnitQuaternion,
      quaternionicRightMultiplyS7 v y =
        quaternionicRightMultiplyS7 u x := by
  apply quaternionic_unique_phase_between y
    (quaternionicRightMultiplyS7 u x)
  exact hxy.symm.trans (quaternionic_hopf_right_invariant u x).symm

end KTLean.Riemann

#print axioms KTLean.Riemann.fiberFromEscrow_escrowOfFiber
#print axioms KTLean.Riemann.escrowOfFiber_fiberFromEscrow
#print axioms KTLean.Riemann.anchored_escrow_unique
#print axioms KTLean.Riemann.anchored_fiber_reconstruction_bijective
#print axioms KTLean.Riemann.anchor_transition_order
#print axioms KTLean.Riemann.anchor_transition_inverse_formula
#print axioms KTLean.Riemann.anchor_transition_inverse_unique
#print axioms KTLean.Riemann.anchors_have_unique_transition
