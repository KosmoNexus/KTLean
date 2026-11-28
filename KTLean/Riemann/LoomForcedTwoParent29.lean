import KTLean.Riemann.LoomEvolvingAddresses28
import KTLean.PascalForcingCapstone
import KTLean.Fano

/-!
# Riemann Module 29 — Steiner Completion and Pascal Two-Parent Forcing

Modules 26–28 show that locally forced Dynamic Zero succession does not
alone force global packet evolution. This module introduces one ACTUAL
interaction of two existing packets:

* Fano address: the unique Steiner completion of the parent addresses;
* Pascal address: an explicitly selected cell of the next row;
* local Flux state: the Dynamic Zero completion of the parent states;
* next context: an exposed input, not silently declared to be forced.

The Pascal control at the selected next-row cell is not freely chosen:
it is the pre-existing Pascal field, identified with the unique field
obeying seed, boundary, and two-parent propagation.

We prove uniqueness of the resulting child GIVEN its chosen Pascal cell
and next context; we prove nonuniqueness if the next context is left free.

Important: the choice of Pascal cell, the decision to pair these two
packets, and the policy for subsequent context remain inputs. This is a
conditional local generation theorem, not a closed global dynamical law,
a ring construction, an eight-simplex, or an RH result.
-/

namespace KTLean.Riemann

open YangBaxterForcingWovenPacket

/-- The Pascal address selected for a child one row after its parents.
    Selection of `position` is EXTERNAL at this stage. -/
def chosenNextCell (row position : Nat) : PascalAddress :=
  { row := row + 1, position := position }

/-- One Fano–Pascal–Flux child of two parent packets. -/
def generatedChild
    (left right : LoomPacket)
    (row position : Nat) (nextContext : Flux) : LoomPacket :=
  { fanoAddress := Fano.system.complete left.fanoAddress right.fanoAddress
    pascalAddress := chosenNextCell row position
    payload :=
      { state := triadicCompletion left.payload.state right.payload.state
        context := nextContext } }

/-- The complete admissibility constraints on a child, with its next
    context fixed. They are drawn from the already formalized operations. -/
def SatisfiesChildConstraints
    (left right : LoomPacket)
    (row position : Nat) (nextContext : Flux)
    (child : LoomPacket) : Prop :=
  child.fanoAddress = Fano.system.complete left.fanoAddress right.fanoAddress ∧
  child.pascalAddress = chosenNextCell row position ∧
  child.payload.state =
    triadicCompletion left.payload.state right.payload.state ∧
  child.payload.context = nextContext

/-- The generated child satisfies all four explicit constraints. -/
theorem generatedChild_satisfies
    (left right : LoomPacket) (row position : Nat) (nextContext : Flux) :
    SatisfiesChildConstraints left right row position nextContext
      (generatedChild left right row position nextContext) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The child is unique once parent pair, cell, and context are fixed. -/
theorem child_unique_given_cell_and_context
    (left right : LoomPacket) (row position : Nat) (nextContext : Flux)
    (child : LoomPacket)
    (h : SatisfiesChildConstraints left right row position nextContext child) :
    child = generatedChild left right row position nextContext := by
  rcases h with ⟨hf, hp, hs, hc⟩
  cases child with
  | mk fano pascal payload =>
    cases payload with
    | mk state context =>
      dsimp [SatisfiesChildConstraints] at hf hp hs hc
      cases hf
      cases hp
      cases hs
      cases hc
      rfl

/-- Strongest uniqueness statement for the specified child rule. -/
theorem existsUnique_child_given_cell_and_context
    (left right : LoomPacket) (row position : Nat) (nextContext : Flux) :
    ∃! child : LoomPacket,
      SatisfiesChildConstraints left right row position nextContext child := by
  refine ⟨generatedChild left right row position nextContext,
    generatedChild_satisfies left right row position nextContext, ?_⟩
  intro child h
  exact child_unique_given_cell_and_context left right row position nextContext child h

/-- The new Fano address obeys Steiner recovery: the left parent and the
    child address recover the right parent. -/
theorem generatedChild_fano_recovers_right
    (left right : LoomPacket) (row position : Nat) (nextContext : Flux) :
    Fano.system.complete left.fanoAddress
      (generatedChild left right row position nextContext).fanoAddress =
        right.fanoAddress := by
  exact Fano.system.complete_left left.fanoAddress right.fanoAddress

/-- The local Flux successor is precisely the Dynamic Zero resolution
    of the two parent states, with the right parent providing the input
    context for this particular interaction. -/
theorem generatedChild_dynamicZero
    (left right : LoomPacket) (row position : Nat) (nextContext : Flux) :
    (generatedChild left right row position nextContext).payload.state =
      TkairosDynamicZero.resolve
        (TkairosDynamicZero.enter right.payload.state left.payload.state) := by
  rfl

/-- A child's Pascal control follows the existing *two-parent* Pascal
    propagation formula, rather than an arbitrarily assigned label. -/
theorem generatedChild_pascal_propagates
    (left right : LoomPacket) (row position : Nat) (nextContext : Flux) :
    (generatedChild left right row position nextContext).pascalControl =
      PascalForcingPropagation.nextRowValue
        (PascalForcingPropagation.propagatedRow row) row position := by
  change PascalMod3.control (row + 1) position =
    PascalForcingPropagation.nextRowValue
      (PascalForcingPropagation.propagatedRow row) row position
  calc
    PascalMod3.control (row + 1) position =
        PascalForcingPropagation.propagate (row + 1) position :=
          (PascalForcingBinomialIdentification.propagate_eq_existing_control
            (row + 1) position).symm
    _ = PascalForcingPropagation.nextRowValue
          (PascalForcingPropagation.propagatedRow row) row position := by
            rfl

/-- Any admissible Pascal field has the same control value at the
    selected child cell: the old Pascal-forcing capstone applies. -/
theorem child_pascal_control_forced
    (field : Nat → Nat → PascalMod3.Control)
    (hField : PascalForcingPropagationUniqueness.SatisfiesPropagation field)
    (left right : LoomPacket) (row position : Nat) (nextContext : Flux) :
    field (row + 1) position =
      (generatedChild left right row position nextContext).pascalControl := by
  exact PascalForcingCapstone.admissible_value_eq_pascal
    field hField (row + 1) position

/-- Even after fixing Fano completion, Pascal propagation, and Dynamic
    Zero local succession, choosing different future contexts makes
    genuinely distinct child packets. -/
theorem next_context_not_forced
    (left right : LoomPacket) (row position : Nat) :
    generatedChild left right row position Flux.zero ≠
      generatedChild left right row position Flux.pos := by
  intro h
  have hc := congrArg (fun p : LoomPacket => p.payload.context) h
  change Flux.zero = Flux.pos at hc
  cases hc

/-- The two children in the preceding obstruction agree on Fano,
    Pascal address and local Flux state. Only future context differs. -/
theorem context_freedom_preserves_forced_components
    (left right : LoomPacket) (row position : Nat) :
    (generatedChild left right row position Flux.zero).fanoAddress =
      (generatedChild left right row position Flux.pos).fanoAddress ∧
    (generatedChild left right row position Flux.zero).pascalAddress =
      (generatedChild left right row position Flux.pos).pascalAddress ∧
    (generatedChild left right row position Flux.zero).payload.state =
      (generatedChild left right row position Flux.pos).payload.state := by
  exact ⟨rfl, rfl, rfl⟩

end KTLean.Riemann

#print axioms KTLean.Riemann.generatedChild_satisfies
#print axioms KTLean.Riemann.child_unique_given_cell_and_context
#print axioms KTLean.Riemann.existsUnique_child_given_cell_and_context
#print axioms KTLean.Riemann.generatedChild_fano_recovers_right
#print axioms KTLean.Riemann.generatedChild_dynamicZero
#print axioms KTLean.Riemann.generatedChild_pascal_propagates
#print axioms KTLean.Riemann.child_pascal_control_forced
#print axioms KTLean.Riemann.next_context_not_forced
#print axioms KTLean.Riemann.context_freedom_preserves_forced_components
