import KTLean.Riemann.ConcreteQuaternionicPhase
import KTLean.Riemann.QuaternionicHopfEscrow
import Mathlib.Tactic

/-!
# Module 25 — Projective Arithmetic Phases and Hopf Gauge Observation

This module uses Module 24's concrete multiplicative realization of Q8
inside the unit quaternions and Modules 17–21's quaternionic Hopf action.

The eight-element group acts faithfully on COMPLETE normalized states S7,
but every action is invisible under the Hopf projection to S4.

The quotient by the central sign is the odd residue group modulo eight.
A choice of positive-sign representatives is not a genuine action of that
quotient on S7: an order-two arithmetic phase lifts to an order-four
transformation. Both possible signs are, nevertheless, invisible on S4.

This is a clean distinction between an arithmetic quotient, a projective
lift, and the geometry's observable. It supplies neither a prime-dependent
observable nor an operator whose spectrum is tied to Riemann zeros.
-/

namespace KTLean.Riemann

/-- Actual right action of the eight concrete quaternionic phases. -/
noncomputable def q8HopfAction (g : Q8Phase) (x : QuaternionicS7) :
    QuaternionicS7 :=
  quaternionicRightMultiplyS7 (q8ConcreteUnit g) x

/-- The concrete quaternionic multiplication law respects action order. -/
theorem q8_hopf_action_composes (g h : Q8Phase) (x : QuaternionicS7) :
    q8HopfAction h (q8HopfAction g x) =
      q8HopfAction (q8Product g h) x := by
  change quaternionicRightMultiplyS7 (q8ConcreteUnit h)
      (quaternionicRightMultiplyS7 (q8ConcreteUnit g) x) =
    quaternionicRightMultiplyS7 (q8ConcreteUnit (q8Product g h)) x
  calc
    quaternionicRightMultiplyS7 (q8ConcreteUnit h)
        (quaternionicRightMultiplyS7 (q8ConcreteUnit g) x) =
      quaternionicRightMultiplyS7
        (unitQuaternionProduct (q8ConcreteUnit g) (q8ConcreteUnit h)) x :=
      quaternionic_right_action_composesS7 _ _ _
    _ = _ := by rw [← q8_concrete_unit_product]

/-- The algebraic identity is the identity transformation on S7. -/
theorem q8_hopf_action_one (x : QuaternionicS7) :
    q8HopfAction q8One x = x := by
  change quaternionicRightMultiplyS7 (q8ConcreteUnit q8One) x = x
  rw [q8_concrete_one]
  exact quaternionic_right_action_identity x

/-- The 8-element action is faithful at every complete S7 state. -/
theorem q8_hopf_action_faithful_at (x : QuaternionicS7) :
    Function.Injective (fun g : Q8Phase => q8HopfAction g x) := by
  intro g h heq
  apply q8_concrete_unit_injective
  apply quaternionic_right_action_injective x
  exact heq

/-- Every concrete Q8 transformation is invisible on S4. -/
theorem q8_hopf_invisible (g : Q8Phase) (x : QuaternionicS7) :
    quaternionicHopf (q8HopfAction g x) = quaternionicHopf x := by
  exact quaternionic_hopf_right_invariant (q8ConcreteUnit g) x

/-- No Hopf image distinguishes two different Q8 actions on one state. -/
theorem q8_hopf_all_actions_same_observation
    (g h : Q8Phase) (x : QuaternionicS7) :
    quaternionicHopf (q8HopfAction g x) =
      quaternionicHopf (q8HopfAction h x) := by
  rw [q8_hopf_invisible, q8_hopf_invisible]

/-- The central sign takes the north state to its antipode. -/
theorem q8_hopf_central_sign_moves_north :
    q8HopfAction q8MinusOne quaternionNorth = quaternionAntipode := by
  change quaternionicRightMultiplyS7
    (q8ConcreteUnit q8MinusOne) quaternionNorth = quaternionAntipode
  rw [q8_concrete_minus_one]
  exact quaternionic_minus_moves_north

/-- The sign is invisible in the arithmetic quotient, but not on S7. -/
theorem q8_arithmetic_phase_does_not_determine_complete_action
    (x : QuaternionicS7) :
    q8Projection q8One = q8Projection q8MinusOne ∧
    q8HopfAction q8One x ≠ q8HopfAction q8MinusOne x := by
  constructor
  · rfl
  · intro heq
    have h := q8_hopf_action_faithful_at x heq
    exact q8_minus_one_nontrivial h.symm

/-- Positive-sign choices give a set-theoretic section of the arithmetic
phase quotient, not a homomorphic lift. -/
def q8PositiveLift (p : BitPhase) : Q8Phase := (false, p)

noncomputable def arithmeticPhaseHopfAttempt
    (p : BitPhase) (x : QuaternionicS7) : QuaternionicS7 :=
  q8HopfAction (q8PositiveLift p) x

/-- The chosen section respects the arithmetic quotient as sets. -/
theorem q8_positive_lift_section (p : BitPhase) :
    q8Projection (q8PositiveLift p) = p := by rfl

/-- The lifted arithmetic generator has order four on S7: twice
    produces a central minus sign rather than the identity. -/
theorem arithmetic_phase_i_square_north :
    arithmeticPhaseHopfAttempt (true, false)
      (arithmeticPhaseHopfAttempt (true, false) quaternionNorth) =
      quaternionAntipode := by
  change q8HopfAction q8I (q8HopfAction q8I quaternionNorth) =
    quaternionAntipode
  rw [q8_hopf_action_composes, (q8_generators_square_minus).1]
  exact q8_hopf_central_sign_moves_north

/-- The positive-sign section does not define an ordinary action of
C2 x C2 on complete Hopf states. -/
theorem arithmetic_phase_positive_lift_not_action :
    ¬ ∀ p q : BitPhase, ∀ x : QuaternionicS7,
        arithmeticPhaseHopfAttempt q (arithmeticPhaseHopfAttempt p x) =
          arithmeticPhaseHopfAttempt (phaseCompose p q) x := by
  intro h
  have htest := h (true, false) (true, false) quaternionNorth
  have hone :
      arithmeticPhaseHopfAttempt
        (phaseCompose (true, false) (true, false)) quaternionNorth =
      quaternionNorth := by
    change q8HopfAction q8One quaternionNorth = quaternionNorth
    exact q8_hopf_action_one quaternionNorth
  have hcontradiction : quaternionAntipode = quaternionNorth := by
    calc
      quaternionAntipode =
          arithmeticPhaseHopfAttempt (true, false)
            (arithmeticPhaseHopfAttempt (true, false) quaternionNorth) :=
        arithmetic_phase_i_square_north.symm
      _ = arithmeticPhaseHopfAttempt
          (phaseCompose (true, false) (true, false)) quaternionNorth := htest
      _ = quaternionNorth := hone
  exact quaternionic_north_antipode_distinct hcontradiction.symm

/-- Even this non-homomorphic section is completely invisible on S4. -/
theorem arithmetic_phase_positive_lift_invisible
    (p : BitPhase) (x : QuaternionicS7) :
    quaternionicHopf (arithmeticPhaseHopfAttempt p x) =
      quaternionicHopf x := by
  exact q8_hopf_invisible (q8PositiveLift p) x

end KTLean.Riemann

#print axioms KTLean.Riemann.q8_hopf_action_composes
#print axioms KTLean.Riemann.q8_hopf_action_one
#print axioms KTLean.Riemann.q8_hopf_action_faithful_at
#print axioms KTLean.Riemann.q8_hopf_invisible
#print axioms KTLean.Riemann.q8_hopf_all_actions_same_observation
#print axioms KTLean.Riemann.q8_hopf_central_sign_moves_north
#print axioms KTLean.Riemann.q8_arithmetic_phase_does_not_determine_complete_action
#print axioms KTLean.Riemann.q8_positive_lift_section
#print axioms KTLean.Riemann.arithmetic_phase_i_square_north
#print axioms KTLean.Riemann.arithmetic_phase_positive_lift_not_action
#print axioms KTLean.Riemann.arithmetic_phase_positive_lift_invisible