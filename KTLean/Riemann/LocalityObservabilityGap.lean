import KTLean.Riemann.TriadicEscrowEquivariance
import KTLean.ProjectionDynamics

/-!
# Module 14 — Locality and the Observability Gap

Formal status: countermodel and conditional classification.

Question: do KT's existing notions of lawful projection and local,
closed dynamics force triadic moves to appear as orientation flips?

Answer: No. The same faithful visible-plus-escrow decomposition supports
BOTH (1) closed but visibly stationary dynamics and (2) closed dynamics
that flip the visible sheet. Both are reversible and total-functional.

A stronger, orbit-local condition, `GeneratorMotionFaithful`, excludes
silent changes to an embedded triadic frame. Combined with an injective
embedding and exact triadic-action compatibility, that condition implies
the orientation-equivariance theorem from Modules 12 and 13.

The new condition is NOT claimed to follow from KT's seven axioms.
Nor is a Riemann-Hypothesis implication asserted here.
-/

namespace KTLean.Riemann

/-! ## Use the actual KT `ProjectionDynamics` interface -/

/-- The projection omits the frame but retains it as exact provenance. -/
def sheetAdmissibleProjection :
    KTLean.AdmissibleProjection FrameSheetState SheetBlock FluxFrame where
  provenance := {
    view := ⟨fun s => s.2⟩
    residue := fun s => s.1
    rebuild := fun b p => (p, b)
    observe_rebuild := by
      intro b p
      rfl
    residue_rebuild := by
      intro b p
      rfl
    rebuild_parts := by
      intro s
      cases s
      rfl
  }

/-- A fixed triadic generator evolves only the escrowed frame. -/
def hiddenLocalDynamics (a : Flux) :
    KTLean.ProjectionDynamics FrameSheetState SheetBlock FluxFrame where
  projection := sheetAdmissibleProjection
  completeStep := hiddenTriadicStep a

/-- The same generator additionally flips the visible sheet. -/
def coupledLocalDynamics (a : Flux) :
    KTLean.ProjectionDynamics FrameSheetState SheetBlock FluxFrame where
  projection := sheetAdmissibleProjection
  completeStep := coupledTriadicStep a

/-- Hidden dynamics are visibly closed: the visible successor is `id`. -/
theorem hidden_local_visiblyClosed (a : Flux) :
    (hiddenLocalDynamics a).VisiblyClosed := by
  refine ⟨id, ?_⟩
  intro s
  rcases s with ⟨p, b⟩
  rfl

/-- Coupled dynamics are also visibly closed: successor is `sheetFlip`. -/
theorem coupled_local_visiblyClosed (a : Flux) :
    (coupledLocalDynamics a).VisiblyClosed := by
  refine ⟨sheetFlip, ?_⟩
  intro s
  rcases s with ⟨p, b⟩
  rfl

/-- Axiom 6 makes a fixed-left generator move every DISTINCT frame. -/
theorem triadic_move_has_no_fixed_distinct_frame
    (a : Flux) (p : FluxFrame) (hp : DistinctFrame p) :
    moveFrame triadicCompletion a p ≠ p := by
  intro heq
  have hflip :=
    moveFrame_flips_orientation
      triadicCompletion completion_satisfies_axiom6 a p hp
  rw [heq] at hflip
  cases h : positiveOrientation p <;> simp [h] at hflip

/-- A hidden move changes the complete state even though the sheet stays. -/
theorem hidden_step_changes_complete_state
    (a : Flux) (p : FluxFrame) (b : SheetBlock)
    (hp : DistinctFrame p) :
    hiddenTriadicStep a (p, b) ≠ (p, b) := by
  intro h
  apply triadic_move_has_no_fixed_distinct_frame a p hp
  exact congrArg (fun s : FrameSheetState => s.1) h

/-- Likewise, the coupled move is genuinely nonstationary. -/
theorem coupled_step_changes_complete_state
    (a : Flux) (p : FluxFrame) (b : SheetBlock)
    (hp : DistinctFrame p) :
    coupledTriadicStep a (p, b) ≠ (p, b) := by
  intro h
  apply triadic_move_has_no_fixed_distinct_frame a p hp
  exact congrArg (fun s : FrameSheetState => s.1) h

/-! ## A strictly stronger kind of local faithfulness -/

/-- A nontrivial generating move must be observable. This is much weaker
than requiring the 2-sheet projection to distinguish every full frame. -/
def GeneratorMotionFaithful
    (step : Flux → FrameSheetState → FrameSheetState) : Prop :=
  ∀ (a : Flux) (p : FluxFrame) (b : SheetBlock),
    DistinctFrame p →
    step a (p, b) ≠ (p, b) →
    frameSheetEscrow.visible (step a (p, b)) ≠
      frameSheetEscrow.visible (p, b)

/-- The coupled model satisfies orbit-local motion faithfulness. -/
theorem coupled_motion_faithful :
    GeneratorMotionFaithful coupledTriadicStep := by
  intro a p b _hp _hmotion
  change sheetFlip b ≠ b
  exact sheetFlip_ne_self b

/-- The hidden model violates it despite preserving complete information. -/
theorem hidden_not_motion_faithful :
    ¬ GeneratorMotionFaithful hiddenTriadicStep := by
  intro h
  have hp : DistinctFrame positiveFrame := by
    simp [DistinctFrame, positiveFrame]
  have hm := hidden_step_changes_complete_state
    Flux.neg positiveFrame CayleyDicksonQuaternion.Block.first hp
  have hob := h Flux.neg positiveFrame
    CayleyDicksonQuaternion.Block.first hp hm
  apply hob
  rfl

/-- Visible closure alone does not supply motion faithfulness. -/
theorem visible_closure_does_not_force_detection :
    (∀ a : Flux, (hiddenLocalDynamics a).VisiblyClosed) ∧
      ¬ GeneratorMotionFaithful hiddenTriadicStep := by
  exact ⟨hidden_local_visiblyClosed, hidden_not_motion_faithful⟩

/-- Even Axiom 6, our actual Axiom-7 realization interface, exact escrow,
reversibility, and visibly closed local dynamics permit silent frame moves.
Here Axiom 7 is relative to the explicitly specified admissible laws. -/
theorem stronger_locality_countermodel :
    TriadicClosure triadicCompletion ∧
    Function.Bijective frameSheetEscrow.decompose ∧
    Axiom7 (admissibleFrameSheetLaw Flux.neg) ∧
    (∀ a : Flux, (hiddenLocalDynamics a).VisiblyClosed) ∧
    (∀ a : Flux, ∀ s : FrameSheetState,
      hiddenTriadicStep a (hiddenTriadicStep a s) = s) ∧
    ¬ GeneratorMotionFaithful hiddenTriadicStep := by
  exact ⟨completion_satisfies_axiom6,
    frameSheetEscrow_bijective,
    frameSheetModel_axiom7 Flux.neg,
    hidden_local_visiblyClosed,
    hiddenStep_involutive,
    hidden_not_motion_faithful⟩

/-! ## Motion faithfulness yields the classification, conditionally -/

/-- Exact triadic-action compatibility and injectivity of the embedding
make every triadic generator a genuine change in the complete state.
If those changes must also be visible, sheet equivariance follows. -/
theorem locally_faithful_projection_equivariant
    (I : OMBTProjectionInterface.Interface)
    (embed : FluxFrame → I.SourceState)
    (step : Flux → I.SourceState → I.SourceState)
    (readSheet : I.VisibleState → SheetBlock)
    (hinj : Function.Injective embed)
    (hstep : ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
      embed (moveFrame triadicCompletion a p) = step a (embed p))
    (hfaith : ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
      step a (embed p) ≠ embed p →
      readSheet (I.visible (step a (embed p))) ≠
        readSheet (I.visible (embed p))) :
    OrientationEquivariant
      (fun p => readSheet (I.visible (embed p))) := by
  apply projection_detection_implies_equivariance
    I embed step readSheet hstep
  intro a p hp
  apply hfaith a p hp
  intro hfixed
  have hframe :
      embed (moveFrame triadicCompletion a p) = embed p := by
    calc
      embed (moveFrame triadicCompletion a p) =
          step a (embed p) := hstep a p hp
      _ = embed p := hfixed
  exact triadic_move_has_no_fixed_distinct_frame a p hp
    (hinj hframe)

/-- Conditional classification: only the orientation sheet and its
reversal survive when the embedded dynamics are locally motion-faithful. -/
theorem locally_faithful_projection_classified
    (I : OMBTProjectionInterface.Interface)
    (embed : FluxFrame → I.SourceState)
    (step : Flux → I.SourceState → I.SourceState)
    (readSheet : I.VisibleState → SheetBlock)
    (hinj : Function.Injective embed)
    (hstep : ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
      embed (moveFrame triadicCompletion a p) = step a (embed p))
    (hfaith : ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
      step a (embed p) ≠ embed p →
      readSheet (I.visible (step a (embed p))) ≠
        readSheet (I.visible (embed p))) :
    (∀ p : FluxFrame, DistinctFrame p →
      readSheet (I.visible (embed p)) = orientationBlock p) ∨
    (∀ p : FluxFrame, DistinctFrame p →
      readSheet (I.visible (embed p)) =
        swapReadout orientationBlock p) := by
  exact equivariant_readout_classification _
    (locally_faithful_projection_equivariant
      I embed step readSheet hinj hstep hfaith)

end KTLean.Riemann

#print axioms KTLean.Riemann.hidden_local_visiblyClosed
#print axioms KTLean.Riemann.coupled_local_visiblyClosed
#print axioms KTLean.Riemann.triadic_move_has_no_fixed_distinct_frame
#print axioms KTLean.Riemann.hidden_step_changes_complete_state
#print axioms KTLean.Riemann.coupled_step_changes_complete_state
#print axioms KTLean.Riemann.coupled_motion_faithful
#print axioms KTLean.Riemann.hidden_not_motion_faithful
#print axioms KTLean.Riemann.visible_closure_does_not_force_detection
#print axioms KTLean.Riemann.stronger_locality_countermodel
#print axioms KTLean.Riemann.locally_faithful_projection_equivariant
#print axioms KTLean.Riemann.locally_faithful_projection_classified
