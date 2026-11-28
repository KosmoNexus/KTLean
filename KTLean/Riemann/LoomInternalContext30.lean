import KTLean.Riemann.LoomForcedTwoParent29

/-!
# Riemann Module 30 — Internal Context and the Obstruction to Forced Autonomy

Module 29 derives the new Fano address from Steiner completion, the Pascal
control from the unique two-parent field, and the local Flux successor from
Dynamic Zero. It leaves the child's context unspecified.

Here the future context is computed from the same parent data, rather than
supplied as an independent input. We compare two concrete total policies:

* `resolvedContext`: use the newly resolved child state as its context;
* `inheritedContext`: use the left parent's state as the child context.

Both are internal, deterministic, and satisfy all of Module 29's forced
Fano/Pascal/Flux constraints. They nonetheless disagree on an explicit
parent pair, and even the next Dynamic Zero resolution can disagree.

Thus being internally generated is not equivalent to being uniquely forced.
We do not claim that either policy is the physical context law. A stronger
axiom or an existing theorem selecting one policy would be needed to close
the evolution. No primes, spectra, or zeta zeros occur in these statements.
-/

namespace KTLean.Riemann

open YangBaxterForcingWovenPacket

/-- A deterministic policy selecting a child's context from its two parents.
    The Pascal cell remains an explicitly selected input. -/
abbrev InternalContextPolicy := LoomPacket → LoomPacket → Flux

/-- Generate a child without an externally supplied context argument. -/
def internallyGeneratedChild
    (policy : InternalContextPolicy)
    (left right : LoomPacket)
    (row position : Nat) : LoomPacket :=
  generatedChild left right row position (policy left right)

/-- The child context is precisely the internal policy's result. -/
theorem internallyGeneratedChild_context
    (policy : InternalContextPolicy)
    (left right : LoomPacket) (row position : Nat) :
    (internallyGeneratedChild policy left right row position).payload.context =
      policy left right := by
  rfl

/-- Every internal policy retains the Fano, Pascal and Flux constraints. -/
theorem internallyGeneratedChild_satisfies
    (policy : InternalContextPolicy)
    (left right : LoomPacket) (row position : Nat) :
    SatisfiesChildConstraints left right row position
      (policy left right)
      (internallyGeneratedChild policy left right row position) := by
  exact generatedChild_satisfies left right row position (policy left right)

/-- Every internal policy produces exactly the same child Fano address. -/
theorem internal_fano_independent_of_policy
    (first second : InternalContextPolicy)
    (left right : LoomPacket) (row position : Nat) :
    (internallyGeneratedChild first left right row position).fanoAddress =
      (internallyGeneratedChild second left right row position).fanoAddress := by
  rfl

/-- Every internal policy produces exactly the same Pascal address/control. -/
theorem internal_pascal_independent_of_policy
    (first second : InternalContextPolicy)
    (left right : LoomPacket) (row position : Nat) :
    (internallyGeneratedChild first left right row position).pascalAddress =
        (internallyGeneratedChild second left right row position).pascalAddress ∧
    (internallyGeneratedChild first left right row position).pascalControl =
        (internallyGeneratedChild second left right row position).pascalControl := by
  exact ⟨rfl, rfl⟩

/-- The locally resolved Flux state also does not depend on the policy. -/
theorem internal_state_independent_of_policy
    (first second : InternalContextPolicy)
    (left right : LoomPacket) (row position : Nat) :
    (internallyGeneratedChild first left right row position).payload.state =
      (internallyGeneratedChild second left right row position).payload.state := by
  rfl

/-- Internal choice A: the resolved child state provides its next context. -/
def resolvedContext : InternalContextPolicy :=
  fun left right => triadicCompletion left.payload.state right.payload.state

/-- Internal choice B: inherit the left parent's state as next context. -/
def inheritedContext : InternalContextPolicy :=
  fun left _right => left.payload.state

/-- Both policies use precisely the same parent information, but differ
    when the parent states are opposite poles. -/
def internalLeftWitness : LoomPacket :=
  { fanoAddress := (0 : Fano.Point)
    pascalAddress := { row := 0, position := 0 }
    payload := { state := Flux.neg, context := Flux.zero } }

def internalRightWitness : LoomPacket :=
  { fanoAddress := (1 : Fano.Point)
    pascalAddress := { row := 0, position := 1 }
    payload := { state := Flux.pos, context := Flux.zero } }

/-- Under opposite-pole parents, completion is literal zero, whereas
    inheriting the left parent chooses the negative pole as context. -/
theorem internal_policy_contexts_disagree :
    resolvedContext internalLeftWitness internalRightWitness = Flux.zero ∧
    inheritedContext internalLeftWitness internalRightWitness = Flux.neg := by
  exact ⟨rfl, rfl⟩

/-- Two deterministic internal policies yield different complete children. -/
theorem internal_generation_not_unique :
    internallyGeneratedChild resolvedContext
      internalLeftWitness internalRightWitness 0 1 ≠
    internallyGeneratedChild inheritedContext
      internalLeftWitness internalRightWitness 0 1 := by
  intro h
  have hc := congrArg (fun p : LoomPacket => p.payload.context) h
  change Flux.zero = Flux.neg at hc
  cases hc

/-- The next local Tkairos step resolves the generated child's state
    against the context it carries from its history. -/
def nextResolvedState (child : LoomPacket) : Flux :=
  TkairosDynamicZero.resolve
    (TkairosDynamicZero.enter child.payload.context child.payload.state)

/-- For a self-context child, the following Dynamic Zero resolution holds
    its state by the diagonal completion identity. -/
theorem resolvedContext_next_holds
    (left right : LoomPacket) (row position : Nat) :
    nextResolvedState
      (internallyGeneratedChild resolvedContext left right row position) =
        triadicCompletion left.payload.state right.payload.state := by
  change triadicCompletion
      (triadicCompletion left.payload.state right.payload.state)
      (triadicCompletion left.payload.state right.payload.state) =
      triadicCompletion left.payload.state right.payload.state
  exact (completion_satisfies_axiom6).1 _

/-- Inherited context can cause a genuinely different second local step. -/
theorem internal_context_changes_next_resolution :
    nextResolvedState
        (internallyGeneratedChild resolvedContext
          internalLeftWitness internalRightWitness 0 1) = Flux.zero ∧
    nextResolvedState
        (internallyGeneratedChild inheritedContext
          internalLeftWitness internalRightWitness 0 1) = Flux.pos := by
  exact ⟨rfl, rfl⟩

/-- Every internally computed child is also compatible with exchanging
    complete packets under the *pointwise* loom map. This weak exchange
    condition does not select the policy. -/
theorem internal_policy_exchange_naturality
    (policy : InternalContextPolicy)
    (right : LoomPacket) (row position : Nat)
    (pair : LoomPacket × LoomPacket) :
    loomMapPair
        (fun left => internallyGeneratedChild policy left right row position)
        (loomExchange pair) =
      loomExchange
        (loomMapPair
          (fun left => internallyGeneratedChild policy left right row position)
          pair) := by
  exact loomExchange_natural
    (fun left => internallyGeneratedChild policy left right row position)
    pair

/-- The obstruction: two internally computed context policies agree on
    every forced structural component yet yield different second-step
    states in one explicit case. -/
theorem internal_autonomy_does_not_force_unique_context :
    (∀ left right row position,
      (internallyGeneratedChild resolvedContext left right row position).payload.state =
        (internallyGeneratedChild inheritedContext left right row position).payload.state) ∧
    (∀ left right row position,
      (internallyGeneratedChild resolvedContext left right row position).fanoAddress =
        (internallyGeneratedChild inheritedContext left right row position).fanoAddress) ∧
    (∀ left right row position,
      (internallyGeneratedChild resolvedContext left right row position).pascalControl =
        (internallyGeneratedChild inheritedContext left right row position).pascalControl) ∧
    nextResolvedState
        (internallyGeneratedChild resolvedContext
          internalLeftWitness internalRightWitness 0 1) ≠
      nextResolvedState
        (internallyGeneratedChild inheritedContext
          internalLeftWitness internalRightWitness 0 1) := by
  refine ⟨(fun left right row position => rfl),
    (fun left right row position => rfl),
    (fun left right row position => rfl), ?_⟩
  intro h
  change Flux.zero = Flux.pos at h
  cases h

end KTLean.Riemann

#print axioms KTLean.Riemann.internallyGeneratedChild_satisfies
#print axioms KTLean.Riemann.internal_fano_independent_of_policy
#print axioms KTLean.Riemann.internal_pascal_independent_of_policy
#print axioms KTLean.Riemann.internal_state_independent_of_policy
#print axioms KTLean.Riemann.internal_policy_contexts_disagree
#print axioms KTLean.Riemann.internal_generation_not_unique
#print axioms KTLean.Riemann.resolvedContext_next_holds
#print axioms KTLean.Riemann.internal_context_changes_next_resolution
#print axioms KTLean.Riemann.internal_policy_exchange_naturality
#print axioms KTLean.Riemann.internal_autonomy_does_not_force_unique_context
