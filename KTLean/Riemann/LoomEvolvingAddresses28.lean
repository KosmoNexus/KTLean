import KTLean.Riemann.LoomLocalSelection27

/-!
# Riemann Module 28 — Evolving Addresses and Context in the KT Loom

Module 27 proves that triadic closure uniquely fixes the local Flux output
for a specified current state and context. It does not specify how the Fano
address, Pascal address, or context itself must change.

This module makes that freedom explicit. The local Dynamic Zero resolution
is unchanged; three arbitrary total maps update the remaining components.

Every such evolution commutes with the already-established faithful packet
exchange. A Pascal-row shift gives a concrete different evolution, even
though both rules obey exactly the same local triadic completion law.

We also show that changing context can affect the SECOND local step, while
the first step's resolved state stays the same. These are mathematical
countermodels to global uniqueness under the present constraints, not
claims about a physical loom or the zeta function.
-/

namespace KTLean.Riemann

open YangBaxterForcingWovenPacket

/-- The freedoms not determined by a local triadic Flux completion. -/
structure LoomAddressDynamics where
  fano : Fano.Point → Fano.Point
  pascal : PascalAddress → PascalAddress
  context : Flux → Flux

/-- The specified local completion runs on the OLD state and context;
    address/context evolution is described independently. -/
def evolveLoom (d : LoomAddressDynamics) (p : LoomPacket) : LoomPacket :=
  { fanoAddress := d.fano p.fanoAddress
    pascalAddress := d.pascal p.pascalAddress
    payload :=
      { state := triadicCompletion p.payload.state p.payload.context
        context := d.context p.payload.context } }

/-- The local resolved state is independent of address/context updates. -/
theorem evolveLoom_local_state (d : LoomAddressDynamics) (p : LoomPacket) :
    (evolveLoom d p).payload.state =
      triadicCompletion p.payload.state p.payload.context := by
  rfl

/-- Axiom 6's local nondegeneracy survives arbitrary address updates. -/
theorem evolveLoom_active_completion
    (d : LoomAddressDynamics) (p : LoomPacket)
    (h : p.payload.state ≠ p.payload.context) :
    (evolveLoom d p).payload.state ≠ p.payload.state ∧
    (evolveLoom d p).payload.state ≠ p.payload.context := by
  change triadicCompletion p.payload.state p.payload.context ≠
      p.payload.state ∧
    triadicCompletion p.payload.state p.payload.context ≠
      p.payload.context
  exact (completion_satisfies_axiom6).2 _ _ h

/-- The Fano/Pascal address and new context are exactly the inputs of d. -/
theorem evolveLoom_fano (d : LoomAddressDynamics) (p : LoomPacket) :
    (evolveLoom d p).fanoAddress = d.fano p.fanoAddress := by
  rfl

theorem evolveLoom_pascal (d : LoomAddressDynamics) (p : LoomPacket) :
    (evolveLoom d p).pascalAddress = d.pascal p.pascalAddress := by
  rfl

theorem evolveLoom_context (d : LoomAddressDynamics) (p : LoomPacket) :
    (evolveLoom d p).payload.context = d.context p.payload.context := by
  rfl

/-- Coherent exchange constrains neither address updates nor context. -/
theorem evolveLoom_exchange_commutes
    (d : LoomAddressDynamics) (pair : LoomPacket × LoomPacket) :
    loomMapPair (evolveLoom d) (loomExchange pair) =
      loomExchange (loomMapPair (evolveLoom d) pair) := by
  exact loomExchange_natural (evolveLoom d) pair

/-- Retaining all three components reproduces Module 26 exactly. -/
def loomIdentityDynamics : LoomAddressDynamics :=
  { fano := id, pascal := id, context := id }

theorem evolveLoom_identity_eq_loomAdvance :
    evolveLoom loomIdentityDynamics = loomAdvance := by
  funext p
  cases p with
  | mk fano pascal payload =>
      cases payload
      rfl

/-- Move the Pascal address to the next row while using the same
    Dynamic Zero transition on the Flux state. -/
def loomPascalRowShift : LoomAddressDynamics :=
  { fano := id
    pascal := fun a => { row := Nat.succ a.row, position := a.position }
    context := id }

/-- A row shift changes the address even though the local Flux step agrees. -/
theorem rowShift_changes_witness :
    evolveLoom loomPascalRowShift loomMotionWitness ≠
      loomAdvance loomMotionWitness := by
  intro h
  have hrow := congrArg
    (fun p : LoomPacket => p.pascalAddress.row) h
  change 1 = 0 at hrow
  cases hrow

/-- Hence triadic closure plus complete-packet Yang–Baxter exchange
    does not select a unique global loom update. -/
theorem evolving_addresses_destroy_global_uniqueness :
    evolveLoom loomPascalRowShift ≠
      evolveLoom loomIdentityDynamics := by
  intro h
  have hpoint := congrFun h loomMotionWitness
  rw [evolveLoom_identity_eq_loomAdvance] at hpoint
  exact rowShift_changes_witness hpoint

/-- Both competing updates have exactly the same local resolution. -/
theorem competing_evolutions_same_local_flux (p : LoomPacket) :
    (evolveLoom loomPascalRowShift p).payload.state =
      (evolveLoom loomIdentityDynamics p).payload.state := by
  rfl

/-- Context may itself evolve: this proposal reverses positive and
    negative contexts around the literal zero, without changing the
    local resolution executed during the same step. -/
def loomContextReversal : LoomAddressDynamics :=
  { fano := id
    pascal := id
    context := fun c => triadicCompletion Flux.zero c }

/-- On the witness, the first resolved state is the same but the context
    is changed from positive to negative. -/
theorem context_reversal_first_step_state :
    (evolveLoom loomContextReversal loomMotionWitness).payload.state =
      (evolveLoom loomIdentityDynamics loomMotionWitness).payload.state := by
  rfl

theorem context_reversal_first_step_context :
    (evolveLoom loomContextReversal loomMotionWitness).payload.context =
      Flux.neg := by
  rfl

/-- Iterating twice distinguishes an evolving context from a fixed one. -/
theorem context_evolution_changes_second_step :
    (evolveLoom loomContextReversal
      (evolveLoom loomContextReversal loomMotionWitness)).payload.state ≠
    (evolveLoom loomIdentityDynamics
      (evolveLoom loomIdentityDynamics loomMotionWitness)).payload.state := by
  decide

/-- The two contexts still give well-defined, Yang–Baxter-compatible
    packet evolutions, despite disagreeing after two updates. -/
theorem distinct_context_evolutions_exchange_compatible
    (pair : LoomPacket × LoomPacket) :
    (loomMapPair (evolveLoom loomIdentityDynamics)
        (loomExchange pair) =
      loomExchange (loomMapPair (evolveLoom loomIdentityDynamics) pair)) ∧
    (loomMapPair (evolveLoom loomContextReversal)
        (loomExchange pair) =
      loomExchange (loomMapPair (evolveLoom loomContextReversal) pair)) := by
  exact ⟨evolveLoom_exchange_commutes _ pair,
    evolveLoom_exchange_commutes _ pair⟩

end KTLean.Riemann

#print axioms KTLean.Riemann.evolveLoom_local_state
#print axioms KTLean.Riemann.evolveLoom_active_completion
#print axioms KTLean.Riemann.evolveLoom_fano
#print axioms KTLean.Riemann.evolveLoom_pascal
#print axioms KTLean.Riemann.evolveLoom_context
#print axioms KTLean.Riemann.evolveLoom_exchange_commutes
#print axioms KTLean.Riemann.evolveLoom_identity_eq_loomAdvance
#print axioms KTLean.Riemann.rowShift_changes_witness
#print axioms KTLean.Riemann.evolving_addresses_destroy_global_uniqueness
#print axioms KTLean.Riemann.competing_evolutions_same_local_flux
#print axioms KTLean.Riemann.context_reversal_first_step_state
#print axioms KTLean.Riemann.context_reversal_first_step_context
#print axioms KTLean.Riemann.context_evolution_changes_second_step
#print axioms KTLean.Riemann.distinct_context_evolutions_exchange_compatible
