import KTLean.Riemann.LoomIntegration26
import KTLean.Axioms

/-!
# Riemann Module 27 — Local Selection of Dynamic Zero

The previous module exhibited two different total packet evolutions that
both commute with faithful Yang–Baxter exchange. Exchange alone does not
choose the evolution law.

This module asks a more specific question: suppose a packet evolves by
one uniform, total, local rule on the three Flux conditions; the rule
fixes diagonal inputs and sends two distinct inputs to neither input.
Is the successor forced?

YES. On the *specified three-element Flux carrier*, those properties
uniquely determine the pre-existing `triadicCompletion` operation.
This uses the actual Axiom 6 specification and the Axiom 7 principle
that the local law has a total functional realization.

Importantly, uniformity and locality are extra restrictions on the
class of loom evolutions being considered. This theorem does not deduce
those restrictions from KT's remaining axioms, and it does not prove
that all physical dynamics must use this specific packet evolution.

No primes, zeta function, critical line, or eight-simplex are assumed.
-/

namespace KTLean.Riemann

open YangBaxterForcingWovenPacket

/-- Any local Flux rule satisfying KT's triadic-closure specification
    agrees with the existing completion table. The three-state carrier
    is essential to the uniqueness result. -/
theorem unique_triadic_flux_rule
    (rule : Flux → Flux → Flux)
    (h : TriadicClosure rule) :
    rule = triadicCompletion := by
  rcases h with ⟨hdiag, hdistinct⟩
  funext state context
  cases state <;> cases context
  · simpa [triadicCompletion] using hdiag Flux.neg
  · have h := hdistinct Flux.neg Flux.zero (by decide)
    cases hr : rule Flux.neg Flux.zero <;> simp_all [triadicCompletion]
  · have h := hdistinct Flux.neg Flux.pos (by decide)
    cases hr : rule Flux.neg Flux.pos <;> simp_all [triadicCompletion]
  · have h := hdistinct Flux.zero Flux.neg (by decide)
    cases hr : rule Flux.zero Flux.neg <;> simp_all [triadicCompletion]
  · simpa [triadicCompletion] using hdiag Flux.zero
  · have h := hdistinct Flux.zero Flux.pos (by decide)
    cases hr : rule Flux.zero Flux.pos <;> simp_all [triadicCompletion]
  · have h := hdistinct Flux.pos Flux.neg (by decide)
    cases hr : rule Flux.pos Flux.neg <;> simp_all [triadicCompletion]
  · have h := hdistinct Flux.pos Flux.zero (by decide)
    cases hr : rule Flux.pos Flux.zero <;> simp_all [triadicCompletion]
  · simpa [triadicCompletion] using hdiag Flux.pos

/-- The specified Dynamic Zero table is one admissible triadic rule. -/
theorem dynamic_zero_rule_is_triadic :
    TriadicClosure triadicCompletion := by
  exact completion_satisfies_axiom6

/-- Lift a UNIFORM local Flux rule to the existing woven packet.
    Fano address, Pascal address, and local context are retained. -/
def liftLocalFluxRule
    (rule : Flux → Flux → Flux)
    (p : LoomPacket) : LoomPacket :=
  { fanoAddress := p.fanoAddress
    pascalAddress := p.pascalAddress
    payload :=
      { state := rule p.payload.state p.payload.context
        context := p.payload.context } }

/-- Every uniform lifted rule preserves the Fano address. -/
theorem liftLocalFluxRule_fano
    (rule : Flux → Flux → Flux) (p : LoomPacket) :
    (liftLocalFluxRule rule p).fanoAddress = p.fanoAddress := by
  rfl

/-- Every uniform lifted rule preserves the Pascal address. -/
theorem liftLocalFluxRule_pascal
    (rule : Flux → Flux → Flux) (p : LoomPacket) :
    (liftLocalFluxRule rule p).pascalAddress = p.pascalAddress := by
  rfl

/-- Every uniform lifted rule retains the context. -/
theorem liftLocalFluxRule_context
    (rule : Flux → Flux → Flux) (p : LoomPacket) :
    (liftLocalFluxRule rule p).payload.context = p.payload.context := by
  rfl

/-- The *old* Dynamic Zero packet step is exactly the lift of
    the independently defined triadic-completion table. -/
theorem lift_completion_eq_loomAdvance :
    liftLocalFluxRule triadicCompletion = loomAdvance := by
  funext p
  cases p with
  | mk fano pascal payload =>
      cases payload
      rfl

/-- Axiom 6's local closure condition determines the entire
    packet update inside the UNIFORM, CONTEXT-PRESERVING lift class. -/
theorem triadic_lift_unique
    (rule : Flux → Flux → Flux)
    (h : TriadicClosure rule) :
    liftLocalFluxRule rule = loomAdvance := by
  rw [unique_triadic_flux_rule rule h]
  exact lift_completion_eq_loomAdvance

/-- A lifted local law commutes with the existing faithful exchange;
    Yang–Baxter coherence alone does not impose triadic closure. -/
theorem any_local_lift_exchange_commutes
    (rule : Flux → Flux → Flux)
    (pair : LoomPacket × LoomPacket) :
    loomMapPair (liftLocalFluxRule rule) (loomExchange pair) =
      loomExchange (loomMapPair (liftLocalFluxRule rule) pair) := by
  exact loomExchange_natural (liftLocalFluxRule rule) pair

/-- A triadic local lift inherits exchange coherence. -/
theorem triadic_lift_exchange_commutes
    (rule : Flux → Flux → Flux)
    (_h : TriadicClosure rule)
    (pair : LoomPacket × LoomPacket) :
    loomMapPair (liftLocalFluxRule rule) (loomExchange pair) =
      loomExchange (loomMapPair (liftLocalFluxRule rule) pair) := by
  exact any_local_lift_exchange_commutes rule pair

/-- Holding cannot be expressed by a uniform triadic-completion law:
    it fails the *active* part of the triadic-closure requirement. -/
theorem no_triadic_lift_equals_hold :
    ¬ ∃ rule : Flux → Flux → Flux,
      TriadicClosure rule ∧ liftLocalFluxRule rule = loomHold := by
  rintro ⟨rule, htriadic, hhold⟩
  have hadvance := triadic_lift_unique rule htriadic
  have heq : loomAdvance = loomHold := hadvance.symm.trans hhold
  exact loomAdvance_moves_witness (congrFun heq loomMotionWitness)

/-- Under uniformity, local triadic closure is SUFFICIENT to select
    exactly one update. This is not yet a uniqueness theorem for the
    whole spatial, temporally evolving KT loom. -/
theorem local_selection_result :
    (∃ rule : Flux → Flux → Flux,
      TriadicClosure rule ∧ liftLocalFluxRule rule = loomAdvance) ∧
    (∀ rule : Flux → Flux → Flux,
      TriadicClosure rule → liftLocalFluxRule rule = loomAdvance) ∧
    (¬ ∃ rule : Flux → Flux → Flux,
      TriadicClosure rule ∧ liftLocalFluxRule rule = loomHold) := by
  constructor
  · exact ⟨triadicCompletion, dynamic_zero_rule_is_triadic,
      lift_completion_eq_loomAdvance⟩
  constructor
  · exact triadic_lift_unique
  · exact no_triadic_lift_equals_hold

end KTLean.Riemann

#print axioms KTLean.Riemann.unique_triadic_flux_rule
#print axioms KTLean.Riemann.dynamic_zero_rule_is_triadic
#print axioms KTLean.Riemann.liftLocalFluxRule_fano
#print axioms KTLean.Riemann.liftLocalFluxRule_pascal
#print axioms KTLean.Riemann.liftLocalFluxRule_context
#print axioms KTLean.Riemann.lift_completion_eq_loomAdvance
#print axioms KTLean.Riemann.triadic_lift_unique
#print axioms KTLean.Riemann.any_local_lift_exchange_commutes
#print axioms KTLean.Riemann.triadic_lift_exchange_commutes
#print axioms KTLean.Riemann.no_triadic_lift_equals_hold
#print axioms KTLean.Riemann.local_selection_result
