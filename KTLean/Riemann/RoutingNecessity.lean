
import KTLean.CayleyDicksonQuaternion

/-!
# Two-Block Routing Necessity

Formal status: conditional structural theorem.

Hypotheses:
1. Two distinct block addresses.
2. A two-sided identity address.
3. Left cancellation for the second address.

Goal:
Show the Cayley-Dickson block routing is forced.

No quaternion multiplication table is assumed
in the uniqueness argument.
-/

namespace KTLean.Riemann

open CayleyDicksonQuaternion

/-- A routing law with a two-sided identity. -/
def HasUnit (r : Block → Block → Block) : Prop :=
  (∀ b, r .first b = b) ∧
  (∀ a, r a .first = a)

/--
Cancellation forces the second-second
interaction to return to the first block.
-/
theorem square_forced
    (r : Block → Block → Block)
    (hu : HasUnit r)
    (hc : Function.Injective
      (r CayleyDicksonQuaternion.Block.second)) :
    r CayleyDicksonQuaternion.Block.second
      CayleyDicksonQuaternion.Block.second =
        CayleyDicksonQuaternion.Block.first := by

  have hs :
      r CayleyDicksonQuaternion.Block.second
        CayleyDicksonQuaternion.Block.first =
          CayleyDicksonQuaternion.Block.second :=
    hu.2 CayleyDicksonQuaternion.Block.second

  have hn :
      r CayleyDicksonQuaternion.Block.second
        CayleyDicksonQuaternion.Block.second ≠
          CayleyDicksonQuaternion.Block.second := by
    intro h
    have hbad :
        CayleyDicksonQuaternion.Block.second =
          CayleyDicksonQuaternion.Block.first :=
      hc (h.trans hs.symm)
    cases hbad

  cases hx :
      r CayleyDicksonQuaternion.Block.second
        CayleyDicksonQuaternion.Block.second with
  | first => rfl
  | second => exact (hn hx).elim

/--
The complete routing table is unique under
the stated identity and cancellation laws.
-/
theorem route_eq_cd
    (r : Block → Block → Block)
    (hu : HasUnit r)
    (hc : Function.Injective (r CayleyDicksonQuaternion.Block.second)) :
    r = CayleyDicksonQuaternion.cdRoute := by

  funext a b
  cases a <;> cases b

  · simpa [CayleyDicksonQuaternion.cdRoute]
      using hu.1 Block.first

  · simpa [CayleyDicksonQuaternion.cdRoute]
      using hu.1 CayleyDicksonQuaternion.Block.second

  · simpa [CayleyDicksonQuaternion.cdRoute]
      using hu.2 CayleyDicksonQuaternion.Block.second

  · simpa [CayleyDicksonQuaternion.cdRoute]
      using square_forced r hu hc

/-- The canonical route satisfies the identity law. -/
theorem cd_hasUnit :
    HasUnit CayleyDicksonQuaternion.cdRoute := by
  constructor
  · intro b
    cases b <;> rfl
  · intro a
    cases a <;> rfl

/-- Routing twice by the same address restores the input. -/
theorem cd_involutive (a b : Block) :
    CayleyDicksonQuaternion.cdRoute a
      (CayleyDicksonQuaternion.cdRoute a b) = b := by
  cases a <;> cases b <;> rfl

/-- The canonical second-block route is injective. -/
theorem cd_cancel_second :
    Function.Injective
      (CayleyDicksonQuaternion.cdRoute CayleyDicksonQuaternion.Block.second) := by
  intro x y h
  have hh :=
    congrArg
      (CayleyDicksonQuaternion.cdRoute CayleyDicksonQuaternion.Block.second) h
  simpa only [cd_involutive] using hh

/-!
A counterexample demonstrates why
cancellation is necessary.
-/

/-- A unital but collapsing routing law. -/
def absorbingRoute : Block → Block → Block
  | .first, b => b
  | .second, _ => .second

theorem absorbing_unital :
    HasUnit absorbingRoute := by
  constructor
  · intro b
    cases b <;> rfl
  · intro a
    cases a <;> rfl

theorem absorbing_not_cancel :
    ¬ Function.Injective (absorbingRoute CayleyDicksonQuaternion.Block.second) := by
  intro h
  have hbad : (Block.first : Block) = CayleyDicksonQuaternion.Block.second :=
    h (show
      absorbingRoute CayleyDicksonQuaternion.Block.second Block.first =
        absorbingRoute CayleyDicksonQuaternion.Block.second CayleyDicksonQuaternion.Block.second from rfl)
  cases hbad

end KTLean.Riemann

#print axioms KTLean.Riemann.square_forced
#print axioms KTLean.Riemann.route_eq_cd
#print axioms KTLean.Riemann.cd_cancel_second
#print axioms KTLean.Riemann.absorbing_not_cancel
