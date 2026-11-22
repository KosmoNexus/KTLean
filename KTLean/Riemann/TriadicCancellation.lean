import KTLean.Axioms
import KTLean.CayleyDicksonQuaternion

/-!
# Triadic Cancellation from KT Axiom 6

Axiom 6 is the existing `TriadicClosure` predicate on `Flux`.
All results below hold for *any* operation satisfying that predicate,
not merely for the concrete `triadicCompletion` function.

The final theorem is an obstruction: a literal operation-preserving
map from triadic completion into the two-block Cayley--Dickson
routing group must be trivial. Nontrivial transport therefore needs
additional structure, rather than a direct algebra homomorphism.

No RH claim is made here.
-/

namespace KTLean.Riemann

/-- The three-state closure law uniquely determines its operation. -/
theorem axiom6_forces_completion
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f) :
    f = triadicCompletion := by
  funext a b
  by_cases hab : a = b
  · subst b
    cases a <;> simpa [triadicCompletion] using (hf.1 _)
  · have ha : f a b ≠ a := (hf.2 a b hab).1
    have hb : f a b ≠ b := (hf.2 a b hab).2
    cases hval : f a b <;>
      cases a <;>
      cases b <;>
      simp_all [triadicCompletion]

/-- Applying the same triadic completion twice restores the input. -/
theorem axiom6_involutive
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a b : Flux) :
    f a (f a b) = b := by
  rw [axiom6_forces_completion f hf]
  cases a <;> cases b <;> rfl

/-- Fixing the first input gives an involution of the flux states. -/
theorem axiom6_fixed_left_involution
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) :
    Function.Involutive (f a) := by
  intro b
  exact axiom6_involutive f hf a b

/-- Cancellation follows from Axiom 6 without a separate assumption. -/
theorem axiom6_left_cancel
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a b c : Flux)
    (h : f a b = f a c) :
    b = c := by
  calc
    b = f a (f a b) := (axiom6_involutive f hf a b).symm
    _ = f a (f a c) := congrArg (f a) h
    _ = c := axiom6_involutive f hf a c

/-- Axiom 6 also forces commutativity on the three-state carrier. -/
theorem axiom6_commutative
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a b : Flux) :
    f a b = f b a := by
  rw [axiom6_forces_completion f hf]
  cases a <;> cases b <;> rfl

/-- Cancellation in the second argument follows by symmetry. -/
theorem axiom6_right_cancel
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a b c : Flux)
    (h : f b a = f c a) :
    b = c := by
  apply axiom6_left_cancel f hf a b c
  calc
    f a b = f b a := axiom6_commutative f hf a b
    _ = f c a := h
    _ = f a c := (axiom6_commutative f hf a c).symm

/-- Every fixed-left triadic completion is a bijection. -/
theorem axiom6_fixed_left_bijective
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) :
    Function.Bijective (f a) := by
  constructor
  · intro b c h
    exact axiom6_left_cancel f hf a b c h
  · intro b
    exact ⟨f a b, axiom6_involutive f hf a b⟩

/-- The triadic operation has no global left identity. -/
theorem axiom6_no_left_identity
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f) :
    ¬ ∃ e : Flux, ∀ b : Flux, f e b = b := by
  rintro ⟨e, he⟩
  cases e with
  | neg =>
      exact (hf.2 Flux.neg Flux.zero (by decide)).2 (he Flux.zero)
  | zero =>
      exact (hf.2 Flux.zero Flux.neg (by decide)).2 (he Flux.neg)
  | pos =>
      exact (hf.2 Flux.pos Flux.zero (by decide)).2 (he Flux.zero)

/--
Every operation-preserving map from a triadic-closure algebra to the
Cayley--Dickson two-block routing group is trivial. The reason is
idempotence: `f a a = a`, whereas the only idempotent in the two-block
group is its identity. This is why cancellation on `Flux` does not
by itself establish cancellation for a projected two-block operation.
-/
theorem axiom6_to_block_hom_trivial
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (route : Flux → CayleyDicksonQuaternion.Block)
    (hroute : ∀ a b : Flux,
      route (f a b) =
        CayleyDicksonQuaternion.cdRoute (route a) (route b)) :
    ∀ a : Flux,
      route a = CayleyDicksonQuaternion.Block.first := by
  intro a
  have hd : route a = route (f a a) := by
    rw [hf.1 a]
  have hs :
      route a =
        CayleyDicksonQuaternion.cdRoute (route a) (route a) := by
    calc
      route a = route (f a a) := hd
      _ = CayleyDicksonQuaternion.cdRoute (route a) (route a) :=
        hroute a a
  cases hr : route a with
  | first => rfl
  | second =>
      simp [hr, CayleyDicksonQuaternion.cdRoute] at hs

end KTLean.Riemann

#print axioms KTLean.Riemann.axiom6_forces_completion
#print axioms KTLean.Riemann.axiom6_involutive
#print axioms KTLean.Riemann.axiom6_fixed_left_involution
#print axioms KTLean.Riemann.axiom6_left_cancel
#print axioms KTLean.Riemann.axiom6_commutative
#print axioms KTLean.Riemann.axiom6_right_cancel
#print axioms KTLean.Riemann.axiom6_fixed_left_bijective
#print axioms KTLean.Riemann.axiom6_no_left_identity
#print axioms KTLean.Riemann.axiom6_to_block_hom_trivial
