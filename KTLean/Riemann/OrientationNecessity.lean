import KTLean.Riemann.TriadicRoutingTransfer

/-!
# Orientation Necessity and Its Exact Limits

Formal status: conditional classification and explicit countermodels.

The source operation is the canonical three-state completion, which
is forced by KT's Axiom 6. On ordered frames of three distinct states,
its fixed-left actions exchange two entries and reverse orientation.

Question: is a two-sheet observation uniquely determined?

Answer:
* Without a condition relating observations to the triadic action,
  Axiom 6 does NOT force the orientation readout (counterexample below).
* If every triadic move is required to flip the observation sheet,
  a readout of distinct frames is uniquely determined UP TO swapping
  the names of the two sheets.
* Fixing the sheet of one reference frame removes that last ambiguity.

This is a finite classification of equivariant readouts. The
requirement of equivariance, the choice of reference frame, and the
use of orientation frames remain explicit representation assumptions.
No 8D-to-4D physical projection or Riemann Hypothesis is derived.
-/

namespace KTLean.Riemann

/-- Every canonical completion step must reverse the observed sheet.
    This is an ADDITIONAL condition on a proposed readout. -/
def OrientationEquivariant (readout : FluxFrame → SheetBlock) : Prop :=
  ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
    readout (moveFrame triadicCompletion a p) =
      CayleyDicksonQuaternion.cdRoute
        CayleyDicksonQuaternion.Block.second (readout p)

/-- The existing orientation readout satisfies the proposed condition. -/
theorem canonical_orientation_equivariant :
    OrientationEquivariant orientationBlock := by
  intro a p hp
  exact orientationBlock_move triadicCompletion
    completion_satisfies_axiom6 a p hp

/-- An equivariant readout agrees with sheet evolution on any history. -/
theorem equivariant_history
    (readout : FluxFrame → SheetBlock)
    (h : OrientationEquivariant readout) :
    ∀ (steps : List Flux) (p : FluxFrame),
      DistinctFrame p →
      readout (frameHistory triadicCompletion steps p) =
        sheetHistory steps (readout p) := by
  intro steps
  induction steps with
  | nil =>
      intro p hp
      rfl
  | cons a rest ih =>
      intro p hp
      calc
        readout (frameHistory triadicCompletion (a :: rest) p) =
            readout (frameHistory triadicCompletion rest
              (moveFrame triadicCompletion a p)) := rfl
        _ = sheetHistory rest
              (readout (moveFrame triadicCompletion a p)) :=
            ih _ (moveFrame_distinct triadicCompletion
              completion_satisfies_axiom6 a p hp)
        _ = sheetHistory rest
              (CayleyDicksonQuaternion.cdRoute
                CayleyDicksonQuaternion.Block.second (readout p)) := by
            rw [h a p hp]
        _ = sheetHistory (a :: rest) (readout p) := rfl

/-- A finite list of histories covering all six distinct ordered triads. -/
def orientationWords : List (List Flux) :=
  [[], [.neg], [.zero], [.pos], [.neg, .zero], [.neg, .pos]]

/-- The orbit of the reference frame under the listed histories. -/
def orientationOrbit : List FluxFrame :=
  orientationWords.map
    (fun w => frameHistory triadicCompletion w positiveFrame)

/-- Every ordered frame with three different entries lies in that orbit.
    This checks a finite statement involving only three flux values. -/
theorem every_distinct_frame_in_orbit (p : FluxFrame) :
    DistinctFrame p → p ∈ orientationOrbit := by
  rcases p with ⟨x, y, z⟩
  unfold DistinctFrame
  cases x <;> cases y <;> cases z <;> decide

/-- The reference frame has the canonical positive sheet. -/
theorem reference_orientation :
    orientationBlock positiveFrame =
      CayleyDicksonQuaternion.Block.first := by
  rfl

/-- Once a readout is equivariant and one reference sheet is fixed,
    its values on ALL distinct ordered frames are forced. -/
theorem normalized_equivariant_unique
    (readout : FluxFrame → SheetBlock)
    (h : OrientationEquivariant readout)
    (hnorm : readout positiveFrame =
      CayleyDicksonQuaternion.Block.first)
    (p : FluxFrame) (hp : DistinctFrame p) :
    readout p = orientationBlock p := by
  have hmem : p ∈ orientationOrbit :=
    every_distinct_frame_in_orbit p hp
  change p ∈ orientationWords.map
    (fun w => frameHistory triadicCompletion w positiveFrame) at hmem
  obtain ⟨w, _hw, hwp⟩ := List.mem_map.mp hmem
  have hr := equivariant_history readout h w positiveFrame
    (by simp [DistinctFrame, positiveFrame] : DistinctFrame positiveFrame)
  have ho := frameHistory_intertwines triadicCompletion
    completion_satisfies_axiom6 w positiveFrame
    (by simp [DistinctFrame, positiveFrame] : DistinctFrame positiveFrame)
  calc
    readout p = readout
        (frameHistory triadicCompletion w positiveFrame) := by rw [hwp]
    _ = sheetHistory w (readout positiveFrame) := hr
    _ = sheetHistory w (orientationBlock positiveFrame) := by
      rw [hnorm, reference_orientation]
    _ = orientationBlock
          (frameHistory triadicCompletion w positiveFrame) := ho.symm
    _ = orientationBlock p := by rw [hwp]

/-- Swap the names of the two observation sheets. -/
def swapReadout (readout : FluxFrame → SheetBlock) :
    FluxFrame → SheetBlock :=
  fun p => CayleyDicksonQuaternion.cdRoute
    CayleyDicksonQuaternion.Block.second (readout p)

/-- Exchanging sheet labels preserves the equivariance condition. -/
theorem swapReadout_equivariant
    (readout : FluxFrame → SheetBlock)
    (h : OrientationEquivariant readout) :
    OrientationEquivariant (swapReadout readout) := by
  intro a p hp
  dsimp [swapReadout]
  rw [h a p hp]

/-- Every equivariant observation has one of precisely two forms on
    distinct frames: orientation or reversed orientation. -/
theorem equivariant_readout_classification
    (readout : FluxFrame → SheetBlock)
    (h : OrientationEquivariant readout) :
    (∀ p : FluxFrame, DistinctFrame p →
      readout p = orientationBlock p) ∨
    (∀ p : FluxFrame, DistinctFrame p →
      readout p = swapReadout orientationBlock p) := by
  cases hbase : readout positiveFrame with
  | first =>
      left
      intro p hp
      exact normalized_equivariant_unique
        readout h hbase p hp
  | second =>
      right
      intro p hp
      have hnorm :
          swapReadout readout positiveFrame =
            CayleyDicksonQuaternion.Block.first := by
        simp [swapReadout, hbase,
          CayleyDicksonQuaternion.cdRoute]
      have heq := normalized_equivariant_unique
        (swapReadout readout)
        (swapReadout_equivariant readout h)
        hnorm p hp
      have hflipped := congrArg
        (CayleyDicksonQuaternion.cdRoute
          CayleyDicksonQuaternion.Block.second) heq
      simpa [swapReadout, cd_involutive] using hflipped

/-- The classification holds for EVERY operation satisfying Axiom 6,
    not only for the concrete completion table. The extra premise is
    that the proposed readout reverses its sheet under each move. -/
theorem axiom6_equivariant_classification
    (f : Flux → Flux → Flux)
    (hf : TriadicClosure f)
    (readout : FluxFrame → SheetBlock)
    (heq : ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
      readout (moveFrame f a p) =
        CayleyDicksonQuaternion.cdRoute
          CayleyDicksonQuaternion.Block.second (readout p)) :
    (∀ p : FluxFrame, DistinctFrame p →
      readout p = orientationBlock p) ∨
    (∀ p : FluxFrame, DistinctFrame p →
      readout p = swapReadout orientationBlock p) := by
  have hcanon : OrientationEquivariant readout := by
    intro a p hp
    simpa only [axiom6_forces_completion f hf] using heq a p hp
  exact equivariant_readout_classification readout hcanon

/-- A second, inequivalent choice of sheet labels is equivariant. -/
theorem reversed_orientation_equivariant :
    OrientationEquivariant (swapReadout orientationBlock) := by
  exact swapReadout_equivariant orientationBlock
    canonical_orientation_equivariant

/-- The two equivariant readouts disagree on the reference frame. -/
theorem sheet_label_ambiguity :
    orientationBlock positiveFrame ≠
      swapReadout orientationBlock positiveFrame := by
  decide

/-- A total observation rule that ignores orientation entirely. -/
def constantSheet (_ : FluxFrame) : SheetBlock :=
  CayleyDicksonQuaternion.Block.first

/-- Axiom 6 and the reference value alone do NOT determine the readout.
    The constant readout and the orientation readout differ on a
    distinct frame while sharing the same reference value. -/
theorem axiom6_alone_does_not_select_orientation :
    TriadicClosure triadicCompletion ∧
    constantSheet positiveFrame = orientationBlock positiveFrame ∧
    (∃ p : FluxFrame, DistinctFrame p ∧
      constantSheet p ≠ orientationBlock p) := by
  refine ⟨completion_satisfies_axiom6, rfl, ?_⟩
  refine ⟨negativeFrame, ?_, ?_⟩
  · simp [DistinctFrame, negativeFrame]
  · decide

/-- Equivariance is a genuine condition: the constant readout fails it. -/
theorem constantSheet_not_equivariant :
    ¬ OrientationEquivariant constantSheet := by
  intro h
  have hflip := h Flux.neg positiveFrame
    (by simp [DistinctFrame, positiveFrame] : DistinctFrame positiveFrame)
  have hbad :
      constantSheet
        (moveFrame triadicCompletion Flux.neg positiveFrame) ≠
        CayleyDicksonQuaternion.cdRoute
          CayleyDicksonQuaternion.Block.second
          (constantSheet positiveFrame) := by
    decide
  exact hbad hflip

end KTLean.Riemann

#print axioms KTLean.Riemann.canonical_orientation_equivariant
#print axioms KTLean.Riemann.equivariant_history
#print axioms KTLean.Riemann.every_distinct_frame_in_orbit
#print axioms KTLean.Riemann.normalized_equivariant_unique
#print axioms KTLean.Riemann.swapReadout_equivariant
#print axioms KTLean.Riemann.equivariant_readout_classification
#print axioms KTLean.Riemann.axiom6_equivariant_classification
#print axioms KTLean.Riemann.reversed_orientation_equivariant
#print axioms KTLean.Riemann.sheet_label_ambiguity
#print axioms KTLean.Riemann.axiom6_alone_does_not_select_orientation
#print axioms KTLean.Riemann.constantSheet_not_equivariant
