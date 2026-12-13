import KTLean.Flux

/-!
# Flux Closure and Transition-Realization Interfaces

## Scope

`TriadicClosure` is a predicate on operations on the explicitly defined
three-element `Flux` type. The finite case proof checks this predicate for
`triadicCompletion`.

The remaining definitions concern a supplied state type, transition relation,
and admissibility predicate. `Realizes` says that a relation is the graph of
a supplied function. `Axiom7` asks for such a function for every admissible
relation; `ConstructiveAxiom7` supplies the realization as data; and
`ComputableAxiom7` additionally supplies decidability of each relation instance.

The theorems prove that a realization is total and functional and that the
stronger supplied interfaces imply the weaker ones. The numbered names are
retained interface names; the module's content is these definitions and
conditional implications.
-/























/-
## Concrete Flux closure predicate

The predicate requires diagonal inputs to remain unchanged. For distinct
inputs it requires the output to differ from both. On the supplied
three-element Flux type, this characterizes the remaining element.
-/

def TriadicClosure (f : Flux → Flux → Flux) : Prop :=
  (∀ a : Flux, f a a = a) ∧
  (∀ a b : Flux, a ≠ b →
    f a b ≠ a ∧ f a b ≠ b)


#check TriadicClosure


theorem completion_satisfies_axiom6 :
    TriadicClosure triadicCompletion := by
  constructor
  · intro a
    cases a <;> rfl
  · intro a b
    cases a <;> cases b <;> decide


/-
## Transition relations and supplied realizations

A relation specifies permitted successor pairs. The definitions below state
when such a relation is the graph of a total function and describe interfaces
that provide these functions for a supplied admissibility predicate.
-/


universe u


/--
A candidate transition law on a state space.

`law s t` means that the law permits state `s`
to be followed by state `t`.
-/
abbrev TransitionLaw (State : Type u) :=
  State → State → Prop


/--
A transition law is total and functional when every
state has one and only one successor state.
-/
def TotalFunctional {State : Type u}
    (law : TransitionLaw State) : Prop :=
  ∀ s : State,
    ∃ t : State,
      law s t ∧
      ∀ t' : State, law s t' → t' = t


/--
A total function `step` realizes a transition law when
the law relates `s` to exactly the state produced by
`step s`.
-/
def Realizes {State : Type u}
    (step : State → State)
    (law : TransitionLaw State) : Prop :=
  ∀ s t, law s t ↔ step s = t


/--
A condition on a supplied admissibility predicate: every relation satisfying
that predicate is the graph of some total state-transition function.
-/
def Axiom7 {State : Type u}
    (Admissible : TransitionLaw State → Prop) : Prop :=
  ∀ law : TransitionLaw State,
    Admissible law →
      ∃ step : State → State, Realizes step law


/--
Any transition law realized by a total function is
necessarily total and functional.
-/
theorem realization_is_totalFunctional
    {State : Type u}
    {step : State → State}
    {law : TransitionLaw State}
    (h : Realizes step law) :
    TotalFunctional law := by
  unfold Realizes at h
  unfold TotalFunctional
  intro s
  refine ⟨step s, ?_, ?_⟩

  · exact (h s (step s)).2 rfl

  · intro t ht
    exact ((h s t).1 ht).symm


#check TransitionLaw
#check TotalFunctional
#check Realizes
#check Axiom7
#check realization_is_totalFunctional


/--
A realization carries the total transition function
together with proof that it exactly implements the law.
-/
structure Realization {State : Type u}
    (law : TransitionLaw State) where
  step : State → State
  realizes : Realizes step law


/--
A data interface for a supplied admissibility predicate. An input of this
type provides a realization, including its state-transition function and
correctness proof, for every relation satisfying the predicate.
-/
def ConstructiveAxiom7 {State : Type u}
    (Admissible : TransitionLaw State → Prop) :=
  (law : TransitionLaw State) →
    Admissible law →
      Realization law


/--
The constructive form of Axiom 7 implies its
propositional existence form.
-/
theorem constructiveAxiom7_implies_axiom7
    {State : Type u}
    {Admissible : TransitionLaw State → Prop}
    (h : ConstructiveAxiom7 Admissible) :
    Axiom7 Admissible := by
  intro law hAdmissible
  let realization := h law hAdmissible
  exact ⟨realization.step, realization.realizes⟩


#check Realization
#check ConstructiveAxiom7
#check constructiveAxiom7_implies_axiom7

/--
A realization together with a `Decidable (law s t)` value for each pair of
states. Both the realizing function and this decidability data are fields
of the supplied structure.
-/
structure DecidableRealization {State : Type u}
    (law : TransitionLaw State) extends Realization law where
  decideLaw : (s t : State) → Decidable (law s t)


/--
A realization interface augmented with decidability. For each relation
satisfying the supplied admissibility predicate, an input of this type
provides a function, its realization proof, and a `Decidable` value for
every proposed transition.
-/
def ComputableAxiom7 {State : Type u}
    (Admissible : TransitionLaw State → Prop) : Type u :=
  (law : TransitionLaw State) →
    Admissible law →
      DecidableRealization law


/--
A supplied family of decidable realizations gives a family of realizations
by projecting away the decidability field.
-/
def computableAxiom7_to_constructiveAxiom7
    {State : Type u}
    {Admissible : TransitionLaw State → Prop}
    (h : ComputableAxiom7 Admissible) :
    ConstructiveAxiom7 Admissible := by
  intro law hAdmissible
  exact (h law hAdmissible).toRealization


/--
The computable form of Axiom 7 implies its
propositional existence form.
-/
theorem computableAxiom7_implies_axiom7
    {State : Type u}
    {Admissible : TransitionLaw State → Prop}
    (h : ComputableAxiom7 Admissible) :
    Axiom7 Admissible := by
  exact constructiveAxiom7_implies_axiom7
    (computableAxiom7_to_constructiveAxiom7 h)


#check DecidableRealization
#check ComputableAxiom7
#check computableAxiom7_to_constructiveAxiom7
#check computableAxiom7_implies_axiom7
