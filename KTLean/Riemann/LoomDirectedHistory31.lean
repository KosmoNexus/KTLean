import KTLean.Riemann.LoomInternalContext30
import KTLean.DirectedTkairos

/-!
# Riemann Module 31 — Directed History, Reversibility, and Memory Loss

Module 30 showed that internal context selection is not unique.
`KTLean.DirectedTkairos` distinguishes orientation of a recorded event
from reversibility of the underlying token dynamics. Here we apply that
same distinction to the generated Fano–Pascal–Flux loom child.

A directed history records a *source packet* and its generated child.
Reversing that record is always possible. But the map from a source
packet to the child need not be injective: generation overwrites the
source's Pascal address. We prove the failure explicitly for BOTH of
Module 30's internal context policies.

In particular, temporal orientation and lossless *event recording* do
not suffice to recover a unique context-selection policy. Nor does
reversing a recorded event imply the forward generation law can be
inverted from its output alone.

This module proves a concrete information-loss obstruction, not a
physical theorem of irreversibility, nor an analytic statement about RH.
-/

namespace KTLean.Riemann

open YangBaxterForcingWovenPacket

/-- A directed edge records its source and target packets. The right
parent and Pascal cell are held fixed when constructing an edge. -/
abbrev LoomDirectedEdge := LoomPacket × LoomPacket

/-- Reverse the direction of a recorded loom event. -/
def reverseLoomEdge (edge : LoomDirectedEdge) : LoomDirectedEdge :=
  (edge.2, edge.1)

/-- Orientation reversal is involutive, without any assumption about
whether the state-generation law is invertible. -/
theorem reverseLoomEdge_involutive :
    Function.Involutive reverseLoomEdge := by
  intro edge
  cases edge
  rfl

/-- One directed, internally generated child event. -/
def forwardLoomEdge
    (policy : InternalContextPolicy)
    (left right : LoomPacket)
    (row position : Nat) : LoomDirectedEdge :=
  (left, internallyGeneratedChild policy left right row position)

/-- The reverse record exists for every forward generation event. -/
def recoveredLoomEdge
    (policy : InternalContextPolicy)
    (left right : LoomPacket)
    (row position : Nat) : LoomDirectedEdge :=
  reverseLoomEdge (forwardLoomEdge policy left right row position)

/-- The source of the forward event is the original left parent. -/
theorem forwardLoomEdge_source
    (policy : InternalContextPolicy) (left right : LoomPacket)
    (row position : Nat) :
    (forwardLoomEdge policy left right row position).1 = left := by
  rfl

/-- The target is exactly the child required by the policy. -/
theorem forwardLoomEdge_target
    (policy : InternalContextPolicy) (left right : LoomPacket)
    (row position : Nat) :
    (forwardLoomEdge policy left right row position).2 =
      internallyGeneratedChild policy left right row position := by
  rfl

/-- Reversing a recorded event recovers the original directed record. -/
theorem recoveredLoomEdge_recovers_forward
    (policy : InternalContextPolicy) (left right : LoomPacket)
    (row position : Nat) :
    reverseLoomEdge
        (recoveredLoomEdge policy left right row position) =
      forwardLoomEdge policy left right row position := by
  rfl

/-- Both internally selected context policies yield directed events
with the same source. -/
theorem competing_policies_same_event_source :
    (forwardLoomEdge resolvedContext
        internalLeftWitness internalRightWitness 0 1).1 =
      (forwardLoomEdge inheritedContext
        internalLeftWitness internalRightWitness 0 1).1 := by
  rfl

/-- Although they share a source, the two policies produce different
complete directed events. Orientation alone does not select a policy. -/
theorem competing_policies_distinct_forward_events :
    forwardLoomEdge resolvedContext
        internalLeftWitness internalRightWitness 0 1 ≠
      forwardLoomEdge inheritedContext
        internalLeftWitness internalRightWitness 0 1 := by
  intro h
  have hchild := congrArg Prod.snd h
  exact internal_generation_not_unique hchild

/-- Two parent packets differing only in their prior Pascal address. -/
def historyLeftA : LoomPacket := internalLeftWitness

def historyLeftB : LoomPacket :=
  { fanoAddress := (0 : Fano.Point)
    pascalAddress := { row := 1, position := 0 }
    payload := { state := Flux.neg, context := Flux.zero } }

/-- The two histories are genuinely different. -/
theorem history_sources_distinct : historyLeftA ≠ historyLeftB := by
  intro h
  have hrow := congrArg
    (fun p : LoomPacket => p.pascalAddress.row) h
  change (0 : Nat) = 1 at hrow
  cases hrow

/-- The resolved-context policy overwrites the prior Pascal address:
two different input packets can produce exactly the same child. -/
theorem resolvedContext_erases_pascal_history :
    internallyGeneratedChild resolvedContext
        historyLeftA internalRightWitness 0 1 =
      internallyGeneratedChild resolvedContext
        historyLeftB internalRightWitness 0 1 := by
  rfl

/-- The inherited-context policy also erases that prior address. -/
theorem inheritedContext_erases_pascal_history :
    internallyGeneratedChild inheritedContext
        historyLeftA internalRightWitness 0 1 =
      internallyGeneratedChild inheritedContext
        historyLeftB internalRightWitness 0 1 := by
  rfl

/-- Child generation under resolved context is not injective in the
left parent, even when the right parent and child cell are fixed. -/
theorem resolvedContext_child_map_not_injective :
    ¬ Function.Injective
      (fun left : LoomPacket =>
        internallyGeneratedChild resolvedContext
          left internalRightWitness 0 1) := by
  intro hinjective
  exact history_sources_distinct
    (hinjective resolvedContext_erases_pascal_history)

/-- The failure of injectivity is not peculiar to the first policy. -/
theorem inheritedContext_child_map_not_injective :
    ¬ Function.Injective
      (fun left : LoomPacket =>
        internallyGeneratedChild inheritedContext
          left internalRightWitness 0 1) := by
  intro hinjective
  exact history_sources_distinct
    (hinjective inheritedContext_erases_pascal_history)

/-- Full directed event records preserve the distinction between source
histories even when the target packets have become indistinguishable. -/
theorem recording_preserves_lost_history :
    forwardLoomEdge resolvedContext historyLeftA internalRightWitness 0 1 ≠
      forwardLoomEdge resolvedContext historyLeftB internalRightWitness 0 1 := by
  intro h
  have hsource := congrArg Prod.fst h
  exact history_sources_distinct hsource

/-- The key obstruction: an oriented record can always be reversed, and
it can preserve the prior history, but the output child alone does not
uniquely determine that history. -/
theorem directed_history_is_not_invertible_child_dynamics :
    Function.Involutive reverseLoomEdge ∧
    (¬ Function.Injective
      (fun left : LoomPacket =>
        internallyGeneratedChild resolvedContext
          left internalRightWitness 0 1)) ∧
    (¬ Function.Injective
      (fun left : LoomPacket =>
        internallyGeneratedChild inheritedContext
          left internalRightWitness 0 1)) := by
  exact ⟨reverseLoomEdge_involutive,
    resolvedContext_child_map_not_injective,
    inheritedContext_child_map_not_injective⟩

end KTLean.Riemann

#print axioms KTLean.Riemann.reverseLoomEdge_involutive
#print axioms KTLean.Riemann.forwardLoomEdge_source
#print axioms KTLean.Riemann.forwardLoomEdge_target
#print axioms KTLean.Riemann.recoveredLoomEdge_recovers_forward
#print axioms KTLean.Riemann.competing_policies_same_event_source
#print axioms KTLean.Riemann.competing_policies_distinct_forward_events
#print axioms KTLean.Riemann.history_sources_distinct
#print axioms KTLean.Riemann.resolvedContext_erases_pascal_history
#print axioms KTLean.Riemann.inheritedContext_erases_pascal_history
#print axioms KTLean.Riemann.resolvedContext_child_map_not_injective
#print axioms KTLean.Riemann.inheritedContext_child_map_not_injective
#print axioms KTLean.Riemann.recording_preserves_lost_history
#print axioms KTLean.Riemann.directed_history_is_not_invertible_child_dynamics
