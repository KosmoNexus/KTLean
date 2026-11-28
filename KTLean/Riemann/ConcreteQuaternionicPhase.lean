import KTLean.Riemann.QuaternionicPhaseCentralExtension
import KTLean.Riemann.QuaternionicHopfGaugeAction
import Mathlib.Tactic

/-!
# Module 24 — Concrete Quaternionic Realization of Q8

The preceding module constructed Q8 in an eight-element signed Boolean
normal form, projecting onto the odd-unit group modulo eight. We now
realize those eight elements as ACTUAL Hamiltonian unit quaternions.

The quaternion components are specified independently of the signed
normal-form multiplication. The multiplication identity is checked
by exhaustive Boolean cases using the four coordinate formulas for
quaternion products. The kernel and quotient are those of Module 23.

We prove an injective multiplicative map to the unit-quaternion carrier,
and an equivalence onto its eight-element image. No continuous or
physical interpretation is asserted. No result about zeta zeros follows.
-/

namespace KTLean.Riemann

open scoped Quaternion

/-- The three imaginary Hamiltonian units, represented as independent
coordinate quadruples. -/
private def quaternionIValue : HQ := ⟨0, 1, 0, 0⟩
private def quaternionJValue : HQ := ⟨0, 0, 1, 0⟩
private def quaternionKValue : HQ := ⟨0, 0, 0, 1⟩

/-- Positive-sign representative of each of the four arithmetic phases. -/
def q8ConcreteBasis : BitPhase → HQ
  | (false, false) => 1
  | (true, false) => quaternionIValue
  | (false, true) => quaternionJValue
  | (true, true) => quaternionKValue

/-- A signed normal form is realized by one of eight concrete quaternions. -/
def q8ConcreteValue (x : Q8Phase) : HQ :=
  if x.1 then -(q8ConcreteBasis x.2) else q8ConcreteBasis x.2

/-- All eight concrete representatives have unit quaternion norm. -/
theorem q8_concrete_norm (x : Q8Phase) :
    Quaternion.normSq (q8ConcreteValue x) = 1 := by
  rcases x with ⟨s, ⟨a, b⟩⟩
  cases s <;> cases a <;> cases b <;>
    norm_num [q8ConcreteValue, q8ConcreteBasis,
      quaternionIValue, quaternionJValue, quaternionKValue,
      Quaternion.normSq_def']

/-- The concrete representative is an element of the existing
unit-quaternion carrier used by the Hopf action. -/
noncomputable def q8ConcreteUnit (x : Q8Phase) : UnitQuaternion :=
  ⟨q8ConcreteValue x, q8_concrete_norm x⟩

/-- The independently specified quaternion coordinates reproduce the
signed Boolean multiplication, including its noncommutative cocycle. -/
theorem q8_concrete_value_product (x y : Q8Phase) :
    q8ConcreteValue (q8Product x y) =
      q8ConcreteValue x * q8ConcreteValue y := by
  rcases x with ⟨sx, ⟨ax, bx⟩⟩
  rcases y with ⟨sy, ⟨ay, yb⟩⟩
  cases sx <;> cases ax <;> cases bx <;>
    cases sy <;> cases ay <;> cases yb <;>
    apply Quaternion.ext <;>
      norm_num [q8ConcreteValue, q8ConcreteBasis,
        quaternionIValue, quaternionJValue, quaternionKValue,
        q8Product, q8Twist, phaseCompose,
        Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul]

/-- The concrete lift is a multiplicative homomorphism. -/
theorem q8_concrete_unit_product (x y : Q8Phase) :
    q8ConcreteUnit (q8Product x y) =
      unitQuaternionProduct (q8ConcreteUnit x) (q8ConcreteUnit y) := by
  apply Subtype.ext
  exact q8_concrete_value_product x y

/-- Distinct signed normal forms have distinct quaternion coordinates. -/
theorem q8_concrete_value_injective : Function.Injective q8ConcreteValue := by
  intro x y h
  rcases x with ⟨sx, ⟨ax, bx⟩⟩
  rcases y with ⟨sy, ⟨ay, yb⟩⟩
  cases sx <;> cases ax <;> cases bx <;>
    cases sy <;> cases ay <;> cases yb
  all_goals
    first
    | rfl
    | exfalso
      have hc := congrArg
        (fun q : HQ => (q.re, q.imI, q.imJ, q.imK)) h
      norm_num [q8ConcreteValue, q8ConcreteBasis,
        quaternionIValue, quaternionJValue, quaternionKValue] at hc

/-- The map into unit quaternions is faithful. -/
theorem q8_concrete_unit_injective : Function.Injective q8ConcreteUnit := by
  intro x y h
  apply q8_concrete_value_injective
  exact congrArg Subtype.val h

/-- The signed identity and central sign coincide with those already
proved to act on Hopf fibers. -/
theorem q8_concrete_one :
    q8ConcreteUnit q8One = quaternionUnitOne := by
  apply Subtype.ext
  apply Quaternion.ext <;>
    norm_num [q8ConcreteUnit, q8ConcreteValue, q8ConcreteBasis,
      q8One, quaternionUnitOne]

theorem q8_concrete_minus_one :
    q8ConcreteUnit q8MinusOne = quaternionUnitMinus := by
  apply Subtype.ext
  apply Quaternion.ext <;>
    norm_num [q8ConcreteUnit, q8ConcreteValue, q8ConcreteBasis,
      q8MinusOne, quaternionUnitMinus]

/-- The quaternion group lives as a finite image inside the full
unit-quaternion carrier. -/
abbrev ConcreteQ8 :=
  {u : UnitQuaternion // ∃ x : Q8Phase, q8ConcreteUnit x = u}

noncomputable def q8IntoConcrete (x : Q8Phase) : ConcreteQ8 :=
  ⟨q8ConcreteUnit x, ⟨x, rfl⟩⟩

/-- The concrete realization is exactly eight-to-eight, with no collisions. -/
theorem q8_into_concrete_bijective : Function.Bijective q8IntoConcrete := by
  constructor
  · intro x y h
    apply q8_concrete_unit_injective
    exact congrArg Subtype.val h
  · intro u
    obtain ⟨x, hx⟩ := u.2
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact hx

/-- Explicit equivalence between the abstract signed normal forms and
this concrete subgroup carrier. Multiplication is respected above. -/
noncomputable def q8ConcreteEquiv : Q8Phase ≃ ConcreteQ8 :=
  Equiv.ofBijective q8IntoConcrete q8_into_concrete_bijective

/-- The equivalence is compatible with actual quaternion multiplication. -/
theorem q8_concrete_equiv_product (x y : Q8Phase) :
    (q8ConcreteEquiv (q8Product x y)).1 =
      unitQuaternionProduct (q8ConcreteEquiv x).1 (q8ConcreteEquiv y).1 := by
  change q8ConcreteUnit (q8Product x y) =
    unitQuaternionProduct (q8ConcreteUnit x) (q8ConcreteUnit y)
  exact q8_concrete_unit_product x y

/-- The concrete realization has the expected imaginary-generator square. -/
theorem q8_concrete_i_square :
    unitQuaternionProduct (q8ConcreteUnit q8I) (q8ConcreteUnit q8I) =
      quaternionUnitMinus := by
  rw [← q8_concrete_unit_product, (q8_generators_square_minus).1,
    q8_concrete_minus_one]

end KTLean.Riemann

#print axioms KTLean.Riemann.q8_concrete_norm
#print axioms KTLean.Riemann.q8_concrete_value_product
#print axioms KTLean.Riemann.q8_concrete_unit_product
#print axioms KTLean.Riemann.q8_concrete_value_injective
#print axioms KTLean.Riemann.q8_concrete_unit_injective
#print axioms KTLean.Riemann.q8_concrete_one
#print axioms KTLean.Riemann.q8_concrete_minus_one
#print axioms KTLean.Riemann.q8_into_concrete_bijective
#print axioms KTLean.Riemann.q8_concrete_equiv_product
#print axioms KTLean.Riemann.q8_concrete_i_square