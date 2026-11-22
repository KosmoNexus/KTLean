import KTLean.Riemann.TriadicCancellation
import KTLean.Riemann.RoutingNecessity

/-!
# Triadic Routing Transfer via an Orientation Frame

Formal status: explicit construction, conditional on KT Axiom 6.

The three-state completion magma is NOT the two-block routing group.
Indeed, `TriadicCancellation.axiom6_to_block_hom_trivial` proves that
any direct operation-preserving map to the two-block group is trivial.

Here the additional *representation structure* is an ordered frame of
three distinct Flux states. It has two cyclic orientations. Every
fixed-left Axiom-6 completion acts on such a frame as a transposition,
so it flips the orientation sheet, irrespective of which Flux element
was used. The sheet action then gives a nontrivial two-block route.

The orientation-frame representation and the assignment of the two
sheets to `Block.first` and `Block.second` are EXPLICIT choices.
This module does NOT derive those choices, projection geometry, or RH
from KT axioms. It proves that, given this representation, Axiom 6
forces the induced sheet switching, cancellation, and block route.
-/

namespace KTLean.Riemann

abbrev FluxFrame := Flux × Flux × Flux
abbrev SheetBlock := CayleyDicksonQuaternion.Block

/-- A frame contains each of the three Flux states exactly once. -/
def DistinctFrame (p : FluxFrame) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

/-- The two cyclic orientations of an ordered, distinct triad. -/
def positiveOrientation (p : FluxFrame) : Bool :=
  match p with
  | (.neg, .zero, .pos) => true
  | (.zero, .pos, .neg) => true
  | (.pos, .neg, .zero) => true
  | _ => false

/-- Apply a fixed-left Flux completion to all three frame entries. -/
def moveFrame (f : Flux → Flux → Flux) (a : Flux)
    (p : FluxFrame) : FluxFrame :=
  (f a p.1, f a p.2.1, f a p.2.2)

/-- Axiom 6 guarantees that each move preserves distinct frames. -/
theorem moveFrame_distinct
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) (p : FluxFrame)
    (hp : DistinctFrame p) :
    DistinctFrame (moveFrame f a p) := by
  rcases p with ⟨x, y, z⟩
  rcases hp with ⟨hxy, hxz, hyz⟩
  change f a x ≠ f a y ∧ f a x ≠ f a z ∧ f a y ≠ f a z
  exact ⟨
    fun h => hxy (axiom6_left_cancel f hf a x y h),
    fun h => hxz (axiom6_left_cancel f hf a x z h),
    fun h => hyz (axiom6_left_cancel f hf a y z h)
  ⟩

/-- Two identical Axiom-6 moves recover the entire ordered frame. -/
theorem moveFrame_involutive
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) (p : FluxFrame) :
    moveFrame f a (moveFrame f a p) = p := by
  rcases p with ⟨x, y, z⟩
  dsimp [moveFrame]
  rw [axiom6_involutive f hf a x,
    axiom6_involutive f hf a y,
    axiom6_involutive f hf a z]

/-- Every left-completion permutes a distinct frame by odd parity. -/
theorem moveFrame_flips_orientation
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) (p : FluxFrame)
    (hp : DistinctFrame p) :
    positiveOrientation (moveFrame f a p) =
      !(positiveOrientation p) := by
  rw [axiom6_forces_completion f hf]
  rcases p with ⟨x, y, z⟩
  cases a <;> cases x <;> cases y <;> cases z <;>
    simp_all [DistinctFrame, moveFrame,
      positiveOrientation, triadicCompletion]

/-- Read the orientation sheet as a two-block address. -/
def orientationBlock (p : FluxFrame) : SheetBlock :=
  if positiveOrientation p then
    CayleyDicksonQuaternion.Block.first
  else
    CayleyDicksonQuaternion.Block.second

/-- A completion step flips the induced two-block sheet. -/
theorem orientationBlock_move
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) (p : FluxFrame)
    (hp : DistinctFrame p) :
    orientationBlock (moveFrame f a p) =
      CayleyDicksonQuaternion.cdRoute
        CayleyDicksonQuaternion.Block.second
        (orientationBlock p) := by
  unfold orientationBlock
  rw [moveFrame_flips_orientation f hf a p hp]
  have flip_route (b : Bool) :
      (if !b then CayleyDicksonQuaternion.Block.first
       else CayleyDicksonQuaternion.Block.second) =
        CayleyDicksonQuaternion.cdRoute
          CayleyDicksonQuaternion.Block.second
          (if b then CayleyDicksonQuaternion.Block.first
           else CayleyDicksonQuaternion.Block.second) := by
    cases b <;> rfl
  exact flip_route (positiveOrientation p)

/-!
## Arbitrary finite histories

The projection is not just a one-step coincidence. It intertwines
arbitrary sequences of triadic-completion moves with two-sheet evolution.
-/

def frameHistory (f : Flux → Flux → Flux) :
    List Flux → FluxFrame → FluxFrame
  | [], p => p
  | a :: rest, p => frameHistory f rest (moveFrame f a p)

def sheetHistory : List Flux → SheetBlock → SheetBlock
  | [], b => b
  | _ :: rest, b =>
      sheetHistory rest
        (CayleyDicksonQuaternion.cdRoute
          CayleyDicksonQuaternion.Block.second b)

theorem frameHistory_distinct
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f) :
    ∀ (steps : List Flux) (p : FluxFrame),
      DistinctFrame p → DistinctFrame (frameHistory f steps p) := by
  intro steps
  induction steps with
  | nil =>
      intro p hp
      exact hp
  | cons a rest ih =>
      intro p hp
      exact ih (moveFrame f a p) (moveFrame_distinct f hf a p hp)

/-- The orientation projection commutes with any finite move history. -/
theorem frameHistory_intertwines
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f) :
    ∀ (steps : List Flux) (p : FluxFrame),
      DistinctFrame p →
      orientationBlock (frameHistory f steps p) =
        sheetHistory steps (orientationBlock p) := by
  intro steps
  induction steps with
  | nil =>
      intro p hp
      rfl
  | cons a rest ih =>
      intro p hp
      calc
        orientationBlock (frameHistory f (a :: rest) p) =
            orientationBlock (frameHistory f rest (moveFrame f a p)) := rfl
        _ = sheetHistory rest (orientationBlock (moveFrame f a p)) :=
            ih (moveFrame f a p) (moveFrame_distinct f hf a p hp)
        _ = sheetHistory (a :: rest) (orientationBlock p) := by
          rw [orientationBlock_move f hf a p hp]
          rfl

/-- Representatives of the two orientation sheets. -/
def positiveFrame : FluxFrame := (.neg, .zero, .pos)
def negativeFrame : FluxFrame := (.neg, .pos, .zero)

def representative : SheetBlock → FluxFrame
  | .first => positiveFrame
  | .second => negativeFrame

theorem representative_distinct (b : SheetBlock) :
    DistinctFrame (representative b) := by
  cases b <;>
    simp [DistinctFrame, representative,
      positiveFrame, negativeFrame]

theorem representative_roundtrip (b : SheetBlock) :
    orientationBlock (representative b) = b := by
  cases b <;> decide

/--
Lift the triadic action to a binary route:
`first` leaves the orientation unchanged; `second` performs
one fixed-left Axiom-6 completion. The choice of `a` is arbitrary.
-/
def projectedRoute
    (f : Flux → Flux → Flux) (a : Flux)
    (left right : SheetBlock) : SheetBlock :=
  match left with
  | .first => orientationBlock (representative right)
  | .second => orientationBlock (moveFrame f a (representative right))

/-- The first sheet is the identity independently of the Flux law. -/
theorem projectedRoute_first
    (f : Flux → Flux → Flux) (a : Flux)
    (b : SheetBlock) :
    projectedRoute f a CayleyDicksonQuaternion.Block.first b = b := by
  exact representative_roundtrip b

/-- Axiom 6 forces the second sheet to reverse the sheet address. -/
theorem projectedRoute_second
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) (b : SheetBlock) :
    projectedRoute f a CayleyDicksonQuaternion.Block.second b =
      CayleyDicksonQuaternion.cdRoute
        CayleyDicksonQuaternion.Block.second b := by
  change orientationBlock (moveFrame f a (representative b)) =
    CayleyDicksonQuaternion.cdRoute
      CayleyDicksonQuaternion.Block.second b
  calc
    orientationBlock (moveFrame f a (representative b)) =
        CayleyDicksonQuaternion.cdRoute
          CayleyDicksonQuaternion.Block.second
          (orientationBlock (representative b)) :=
      orientationBlock_move f hf a (representative b)
        (representative_distinct b)
    _ = CayleyDicksonQuaternion.cdRoute
          CayleyDicksonQuaternion.Block.second b := by
      rw [representative_roundtrip]

/-- The induced route has a two-sided identity. -/
theorem projectedRoute_hasUnit
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) :
    HasUnit (projectedRoute f a) := by
  constructor
  · intro b
    exact projectedRoute_first f a b
  · intro b
    cases b with
    | first =>
        exact projectedRoute_first f a _
    | second =>
        exact (projectedRoute_second f hf a
          CayleyDicksonQuaternion.Block.first).trans rfl

/-- Applying the second-sheet action twice restores the address. -/
theorem projectedRoute_second_involutive
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) (b : SheetBlock) :
    projectedRoute f a CayleyDicksonQuaternion.Block.second
      (projectedRoute f a CayleyDicksonQuaternion.Block.second b) = b := by
  rw [projectedRoute_second f hf, projectedRoute_second f hf]
  exact cd_involutive CayleyDicksonQuaternion.Block.second b

/-- Induced cancellation, with no independent cancellation hypothesis. -/
theorem projectedRoute_second_cancel
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) :
    Function.Injective
      (projectedRoute f a CayleyDicksonQuaternion.Block.second) := by
  intro x y h
  have hh :=
    congrArg
      (projectedRoute f a CayleyDicksonQuaternion.Block.second) h
  simpa only [projectedRoute_second_involutive f hf] using hh

/-- Apply the previous module's uniqueness theorem to the induced route. -/
theorem projectedRoute_eq_cd
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a : Flux) :
    projectedRoute f a = CayleyDicksonQuaternion.cdRoute := by
  exact route_eq_cd
    (projectedRoute f a)
    (projectedRoute_hasUnit f hf a)
    (projectedRoute_second_cancel f hf a)

/-- The two-block result is independent of which Flux generator was used. -/
theorem projectedRoute_generator_independent
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (a b : Flux) :
    projectedRoute f a = projectedRoute f b := by
  calc
    projectedRoute f a = CayleyDicksonQuaternion.cdRoute :=
      projectedRoute_eq_cd f hf a
    _ = projectedRoute f b := (projectedRoute_eq_cd f hf b).symm

/--
A countermodel: Axiom 6 can coexist with a total, unital, but
noncancellative route. Hence it cannot force *arbitrary* routing
without specifying a structure-respecting transfer mechanism.
-/
theorem closure_with_collapsing_route :
    TriadicClosure triadicCompletion ∧
    HasUnit absorbingRoute ∧
    ¬ Function.Injective
      (absorbingRoute CayleyDicksonQuaternion.Block.second) := by
  exact ⟨completion_satisfies_axiom6,
    absorbing_unital, absorbing_not_cancel⟩

/-- The collapsing route's one-step law is nevertheless total-functional. -/
def absorbingStepLaw : TransitionLaw SheetBlock :=
  fun s t => absorbingRoute CayleyDicksonQuaternion.Block.second s = t

theorem absorbingStepLaw_totalFunctional :
    TotalFunctional absorbingStepLaw := by
  exact realization_is_totalFunctional
    (step := absorbingRoute CayleyDicksonQuaternion.Block.second)
    (law := absorbingStepLaw)
    (by intro s t; rfl)

end KTLean.Riemann

#print axioms KTLean.Riemann.moveFrame_distinct
#print axioms KTLean.Riemann.moveFrame_involutive
#print axioms KTLean.Riemann.moveFrame_flips_orientation
#print axioms KTLean.Riemann.orientationBlock_move
#print axioms KTLean.Riemann.frameHistory_distinct
#print axioms KTLean.Riemann.frameHistory_intertwines
#print axioms KTLean.Riemann.representative_roundtrip
#print axioms KTLean.Riemann.projectedRoute_second
#print axioms KTLean.Riemann.projectedRoute_hasUnit
#print axioms KTLean.Riemann.projectedRoute_second_involutive
#print axioms KTLean.Riemann.projectedRoute_second_cancel
#print axioms KTLean.Riemann.projectedRoute_eq_cd
#print axioms KTLean.Riemann.projectedRoute_generator_independent
#print axioms KTLean.Riemann.closure_with_collapsing_route
#print axioms KTLean.Riemann.absorbingStepLaw_totalFunctional
