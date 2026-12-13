import KTLean.Monad

/-!
# Iteration Commuting with a Supplied Involution

## Scope

`System` supplies a state type, transition function, base state, and an
involution called `deck`. It also supplies proofs that the base differs from
its deck image and that the transition commutes with this involution.

`HalfClosure` supplies a positive time `n` and a proof that the orbit reaches
`deck base` at that time. From these hypotheses, the module proves that the
orbit does not return at `n` and does return at `n + n`.

`fullPeriod` names this defined doubled return time. Minimality is a separate
predicate, `PrimitiveReturn`; the doubled-return theorem does not establish
it. The results are conditional facts about the supplied function and
involution.
-/

universe u

namespace SpinorOrbit


/-
## Iterated evolution
-/

/--
Apply a state transition `n` times.
-/
def advance
    {State : Type u}
    (step : State → State) :
    Nat → State → State

  | 0, state =>
      state

  | Nat.succ n, state =>
      step
        (advance step n state)


@[simp]
theorem advance_zero
    {State : Type u}
    (step : State → State)
    (state : State) :

    advance step 0 state =
      state := by

  rfl


@[simp]
theorem advance_succ
    {State : Type u}
    (step : State → State)
    (n : Nat)
    (state : State) :

    advance step (Nat.succ n) state =

      step
        (advance step n state) := by

  rfl


/--
Advancing by `n + m` is equivalent to first advancing by
`n` and then by `m`.
-/
theorem advance_add
    {State : Type u}
    (step : State → State)
    (n m : Nat)
    (state : State) :

    advance step (n + m) state =

      advance step m
        (advance step n state) := by

  induction m with

  | zero =>
      simp

  | succ m ih =>

      rw [Nat.add_succ]

      change
        step
          (advance step (n + m) state) =
        step
          (
            advance step m
              (advance step n state)
          )

      rw [ih]


/-
## Spinor system
-/

/--
Data for a transition commuting with a supplied involution.

The involution law, distinction of the base from its image, and commutation
law are explicit proof fields of this structure.
-/
structure System where

  State :
    Type u

  step :
    State → State

  base :
    State

  deck :
    State → State

  deck_involutive :
    Function.Involutive deck

  base_ne_deck :
    base ≠ deck base

  step_deck_commute :
    ∀ state : State,

      step (deck state) =
        deck (step state)


namespace System


/--
The state reached after `n` iterations of the supplied transition from the base.
-/
def stateAt
    (S : System) :
    Nat → S.State :=

  fun n =>
    advance S.step n S.base


/--
The orbit returns at time `n` when the evolved state is
the original base state.
-/
def ReturnsAt
    (S : System)
    (n : Nat) :
    Prop :=

  S.stateAt n =
    S.base


/--
The orbit reaches its deck partner at time `n`.
-/
def ReachesDeckAt
    (S : System)
    (n : Nat) :
    Prop :=

  S.stateAt n =
    S.deck S.base


/--
Every orbit returns at time zero.
-/
@[simp]
theorem returnsAt_zero
    (S : System) :

    S.ReturnsAt 0 := by

  rfl


/--
Iterated evolution commutes with the deck transformation.
-/
theorem advance_deck_commute
    (S : System)
    (n : Nat)
    (state : S.State) :

    advance S.step n
        (S.deck state) =

      S.deck
        (advance S.step n state) := by

  induction n with

  | zero =>
      rfl

  | succ n ih =>

      change
        S.step
          (
            advance S.step n
              (S.deck state)
          ) =

        S.deck
          (
            S.step
              (advance S.step n state)
          )

      rw [ih]

      exact
        S.step_deck_commute
          (
            advance S.step n state
          )


/-
## Half-closure
-/

/--
A supplied positive iteration count and proof that the orbit reaches the
deck image of the base at that count.
-/
structure HalfClosure
    (S : System) where

  halfPeriod :
    Nat

  positive :
    0 < halfPeriod

  reaches_deck :
    S.ReachesDeckAt halfPeriod


namespace HalfClosure


/--
A half-period cannot already be a return to the base state.
-/
theorem not_returns_at_half
    {S : System}
    (H : HalfClosure S) :

    ¬ S.ReturnsAt H.halfPeriod := by

  intro hreturn

  have hdeck :
      S.base =
        S.deck S.base := by

    calc

      S.base =
          S.stateAt H.halfPeriod :=

        hreturn.symm

      _ =
          S.deck S.base :=

        H.reaches_deck

  exact
    S.base_ne_deck
      hdeck


/--
Two traversals of the supplied half-period return to the base, using the
assumed commutation and involution laws.
-/
theorem returns_at_double
    {S : System}
    (H : HalfClosure S) :

    S.ReturnsAt
      (H.halfPeriod + H.halfPeriod) := by

  unfold System.ReturnsAt
  unfold System.stateAt

  rw [
    advance_add
  ]

  have hhalf :
      advance S.step H.halfPeriod S.base =
        S.deck S.base :=

    H.reaches_deck

  rw [hhalf]

  rw [
    S.advance_deck_commute
  ]

  rw [hhalf]

  exact
    S.deck_involutive
      S.base


/--
The defined doubled return time associated with a supplied half-closure.
Minimality is a separate property.
-/
def fullPeriod
    {S : System}
    (H : HalfClosure S) :
    Nat :=

  H.halfPeriod +
    H.halfPeriod


/--
The defined doubled return time equals twice the supplied half-period.
-/
theorem fullPeriod_eq_two_mul
    {S : System}
    (H : HalfClosure S) :

    H.fullPeriod =
      2 * H.halfPeriod := by

  unfold fullPeriod

  exact
    (two_mul H.halfPeriod).symm


/--
The defined doubled return time is positive.
-/
theorem fullPeriod_positive
    {S : System}
    (H : HalfClosure S) :

    0 < H.fullPeriod := by

  rw [
    H.fullPeriod_eq_two_mul
  ]

  exact
    Nat.mul_pos
      (by decide)
      H.positive


/--
The supplied half-closure hypotheses imply a return at the defined doubled time.
-/
theorem fullPeriod_returns
    {S : System}
    (H : HalfClosure S) :

    S.ReturnsAt H.fullPeriod := by

  exact
    H.returns_at_double


end HalfClosure


/-
## Primitive recurrence
-/

/--
A positive return is primitive when no smaller positive
time is also a return.
-/
def PrimitiveReturn
    (S : System)
    (n : Nat) :
    Prop :=

  S.ReturnsAt n
    ∧

  0 < n
    ∧

  ∀ m : Nat,

    0 < m →

    m < n →

    ¬ S.ReturnsAt m


/--
A primitive-return witness includes positivity of its return time.
-/
theorem PrimitiveReturn.positive
    {S : System}
    {n : Nat}
    (hprimitive :
      S.PrimitiveReturn n) :

    0 < n := by

  exact
    hprimitive.2.1


/--
A primitive-return witness includes the return equality.
-/
theorem PrimitiveReturn.returns
    {S : System}
    {n : Nat}
    (hprimitive :
      S.PrimitiveReturn n) :

    S.ReturnsAt n := by

  exact
    hprimitive.1


/--
A primitive return has no smaller positive return time.
-/
theorem PrimitiveReturn.no_earlier_return
    {S : System}
    {n m : Nat}
    (hprimitive :
      S.PrimitiveReturn n)
    (hm_positive :
      0 < m)
    (hm_less :
      m < n) :

    ¬ S.ReturnsAt m := by

  exact
    hprimitive.2.2
      m
      hm_positive
      hm_less


/-
## Collected conditional return properties
-/

/--
Under the supplied system and half-closure hypotheses, the orbit reaches
the deck image but not the base at the supplied half-period, and returns
to the base at the defined doubled time.
-/
theorem double_cover_separation
    {S : System}
    (H : HalfClosure S) :

    S.ReachesDeckAt H.halfPeriod
      ∧

    ¬ S.ReturnsAt H.halfPeriod
      ∧

    S.ReturnsAt H.fullPeriod := by

  exact
    ⟨
      H.reaches_deck,
      H.not_returns_at_half,
      H.fullPeriod_returns
    ⟩


end System

end SpinorOrbit
