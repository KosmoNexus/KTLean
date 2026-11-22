import KTLean.Riemann.OrientationNecessity
import KTLean.OMBTProjectionInterface

/-!
# Triadic Escrow Equivariance — Module 13

Formal status: exact implication and explicit countermodel.

The existing OMBT interface requires lossless decomposition into a visible
state and an escrow state. It does NOT prescribe the visible action induced
by a triadic frame move. Axiom 6 makes each frame move reversible, but a
reversible complete transition may leave the visible sheet unchanged.

This module proves:
1. On the two-element sheet type, *detecting each triadic move* is exactly
   the additional condition needed for orientation equivariance.
2. Under that condition, the orientation readout is unique up to global
   exchange of the two sheet labels (using Module 12).
3. Two complete, reversible, total-functional systems use precisely the
   SAME lossless visible-plus-escrow interface. In one, each triadic move
   leaves the visible sheet fixed; in the other, each move flips it.
4. Thus Axiom 6, total functional evolution, and lossless escrow alone
   do not force orientation equivariance. An observable-coupling law is
   still an explicit, independent obligation.

No assertion about physical 8D-to-4D projection or RH is made.
-/

namespace KTLean.Riemann

/-! ## The minimal two-sheet observability condition -/

/-- The unique nonidentity permutation of the two routing sheets. -/
def sheetFlip (b : SheetBlock) : SheetBlock :=
  CayleyDicksonQuaternion.cdRoute
    CayleyDicksonQuaternion.Block.second b

theorem sheetFlip_involutive (b : SheetBlock) :
    sheetFlip (sheetFlip b) = b := by
  cases b <;> rfl

theorem sheetFlip_ne_self (b : SheetBlock) :
    sheetFlip b ≠ b := by
  cases b <;> decide

/-- On two sheets, any unequal result MUST be the flipped sheet. -/
theorem different_sheets_force_flip (x y : SheetBlock)
    (h : y ≠ x) : y = sheetFlip x := by
  cases x <;> cases y <;>
    simp_all [sheetFlip, CayleyDicksonQuaternion.cdRoute]

/-- A readout detects every generator move on distinct ordered triads. -/
def DetectsTriadicMoves (readout : FluxFrame → SheetBlock) : Prop :=
  ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
    readout (moveFrame triadicCompletion a p) ≠ readout p

/-- On a two-sheet codomain, generator detection equals equivariance. -/
theorem detects_moves_iff_equivariant
    (readout : FluxFrame → SheetBlock) :
    DetectsTriadicMoves readout ↔ OrientationEquivariant readout := by
  constructor
  · intro h a p hp
    exact different_sheets_force_flip
      (readout p)
      (readout (moveFrame triadicCompletion a p))
      (h a p hp)
  · intro h a p hp
    rw [h a p hp]
    exact sheetFlip_ne_self (readout p)

/-- Detection, rather than an independently postulated equivariance
    equation, suffices to classify every readout on distinct frames. -/
theorem detecting_readout_classification
    (readout : FluxFrame → SheetBlock)
    (h : DetectsTriadicMoves readout) :
    (∀ p : FluxFrame, DistinctFrame p →
      readout p = orientationBlock p) ∨
    (∀ p : FluxFrame, DistinctFrame p →
      readout p = swapReadout orientationBlock p) := by
  exact equivariant_readout_classification readout
    ((detects_moves_iff_equivariant readout).mp h)

/-- The orientation readout actually detects every generating move. -/
theorem canonical_orientation_detects_moves :
    DetectsTriadicMoves orientationBlock := by
  exact (detects_moves_iff_equivariant orientationBlock).mpr
    canonical_orientation_equivariant

/-! ## A faithful visible-plus-escrow interface -/

/-- A complete frame together with an independent visible sheet. -/
abbrev FrameSheetState := FluxFrame × SheetBlock

/-- The full state is exactly visible sheet + escrowed frame.
    This is an explicit witness to the OMBT informational interface. -/
def frameSheetEscrow : OMBTProjectionInterface.Interface where
  SourceState := FrameSheetState
  VisibleState := SheetBlock
  EscrowState := FluxFrame
  decompose := fun s => (s.2, s.1)
  reconstruct := fun data => (data.2, data.1)
  reconstruct_decompose := by
    intro s
    cases s
    rfl
  decompose_reconstruct := by
    intro data
    cases data
    rfl

/-- Exact round-trip: none of the complete state is lost. -/
theorem frameSheetEscrow_roundtrip (s : FrameSheetState) :
    frameSheetEscrow.reconstruct
      (frameSheetEscrow.decompose s) = s := by
  exact frameSheetEscrow.reconstruct_decompose s

/-- The complete decomposition is injective and surjective. -/
theorem frameSheetEscrow_bijective :
    Function.Bijective frameSheetEscrow.decompose := by
  exact ⟨frameSheetEscrow.decompose_injective,
    frameSheetEscrow.decompose_surjective⟩

/-! ## Two reversible dynamics on the same lossless projection -/

/-- Triadic evolution can act entirely in escrow, with visible sheet fixed. -/
def hiddenTriadicStep (a : Flux)
    (s : FrameSheetState) : FrameSheetState :=
  (moveFrame triadicCompletion a s.1, s.2)

/-- An alternative coupling flips the visible sheet on each triadic move. -/
def coupledTriadicStep (a : Flux)
    (s : FrameSheetState) : FrameSheetState :=
  (moveFrame triadicCompletion a s.1, sheetFlip s.2)

/-- The hidden dynamics commute with visible-plus-escrow decomposition. -/
theorem hiddenStep_decompose_commutes
    (a : Flux) (s : FrameSheetState) :
    frameSheetEscrow.decompose (hiddenTriadicStep a s) =
      (frameSheetEscrow.visible s,
        moveFrame triadicCompletion a (frameSheetEscrow.escrow s)) := by
  rcases s with ⟨p, b⟩
  rfl

/-- The coupled dynamics also commute with the SAME decomposition. -/
theorem coupledStep_decompose_commutes
    (a : Flux) (s : FrameSheetState) :
    frameSheetEscrow.decompose (coupledTriadicStep a s) =
      (sheetFlip (frameSheetEscrow.visible s),
        moveFrame triadicCompletion a (frameSheetEscrow.escrow s)) := by
  rcases s with ⟨p, b⟩
  rfl

/-- Exact reconstruction intertwines the hidden dynamics. -/
theorem hiddenStep_reconstruct_commutes
    (a : Flux) (data : SheetBlock × FluxFrame) :
    frameSheetEscrow.reconstruct
      (data.1, moveFrame triadicCompletion a data.2) =
      hiddenTriadicStep a (frameSheetEscrow.reconstruct data) := by
  rcases data with ⟨b, p⟩
  rfl

/-- Exact reconstruction also intertwines the coupled dynamics. -/
theorem coupledStep_reconstruct_commutes
    (a : Flux) (data : SheetBlock × FluxFrame) :
    frameSheetEscrow.reconstruct
      (sheetFlip data.1, moveFrame triadicCompletion a data.2) =
      coupledTriadicStep a (frameSheetEscrow.reconstruct data) := by
  rcases data with ⟨b, p⟩
  rfl

/-- Even the dynamics that conceal orientation are involutive. -/
theorem hiddenStep_involutive
    (a : Flux) (s : FrameSheetState) :
    hiddenTriadicStep a (hiddenTriadicStep a s) = s := by
  rcases s with ⟨p, b⟩
  change
    (moveFrame triadicCompletion a
      (moveFrame triadicCompletion a p), b) = (p, b)
  rw [moveFrame_involutive triadicCompletion
    completion_satisfies_axiom6 a p]

/-- The coupled dynamics are likewise involutive. -/
theorem coupledStep_involutive
    (a : Flux) (s : FrameSheetState) :
    coupledTriadicStep a (coupledTriadicStep a s) = s := by
  rcases s with ⟨p, b⟩
  change
    (moveFrame triadicCompletion a
      (moveFrame triadicCompletion a p), sheetFlip (sheetFlip b)) = (p, b)
  rw [moveFrame_involutive triadicCompletion
    completion_satisfies_axiom6 a p, sheetFlip_involutive b]

/-- The graph of each concrete step is total-functional. -/
def hiddenStepLaw (a : Flux) : TransitionLaw FrameSheetState :=
  fun s t => hiddenTriadicStep a s = t

def coupledStepLaw (a : Flux) : TransitionLaw FrameSheetState :=
  fun s t => coupledTriadicStep a s = t

theorem hiddenStep_totalFunctional (a : Flux) :
    TotalFunctional (hiddenStepLaw a) := by
  exact realization_is_totalFunctional
    (step := hiddenTriadicStep a)
    (law := hiddenStepLaw a)
    (by intro s t; rfl)

theorem coupledStep_totalFunctional (a : Flux) :
    TotalFunctional (coupledStepLaw a) := by
  exact realization_is_totalFunctional
    (step := coupledTriadicStep a)
    (law := coupledStepLaw a)
    (by intro s t; rfl)

/-- The two proposed transition laws are the admissible laws of this
    explicit model. No other laws are assumed admissible here. -/
def admissibleFrameSheetLaw (a : Flux)
    (law : TransitionLaw FrameSheetState) : Prop :=
  law = hiddenStepLaw a ∨ law = coupledStepLaw a

/-- Both dynamics satisfy the actual propositional form of KT Axiom 7,
    relative to the specified class of admissible laws. -/
theorem frameSheetModel_axiom7 (a : Flux) :
    Axiom7 (admissibleFrameSheetLaw a) := by
  intro law hlaw
  rcases hlaw with hhidden | hcoupled
  · subst law
    refine ⟨hiddenTriadicStep a, ?_⟩
    intro s t
    rfl
  · subst law
    refine ⟨coupledTriadicStep a, ?_⟩
    intro s t
    rfl

/-- Under the hidden dynamics, no triadic move changes the visible sheet. -/
theorem hiddenStep_visible_fixed
    (a : Flux) (s : FrameSheetState) :
    frameSheetEscrow.visible (hiddenTriadicStep a s) =
      frameSheetEscrow.visible s := by
  rcases s with ⟨p, b⟩
  rfl

/-- Under the coupled dynamics, every move visibly flips its sheet. -/
theorem coupledStep_visible_flips
    (a : Flux) (s : FrameSheetState) :
    frameSheetEscrow.visible (coupledTriadicStep a s) =
      sheetFlip (frameSheetEscrow.visible s) := by
  rcases s with ⟨p, b⟩
  rfl

/-- The hidden complete transition is reversible and lossless, yet cannot
    satisfy the proposed visible-sheet equivariance law. -/
theorem hiddenStep_not_equivariant :
    ¬ (∀ (a : Flux) (s : FrameSheetState), DistinctFrame s.1 →
      frameSheetEscrow.visible (hiddenTriadicStep a s) =
        sheetFlip (frameSheetEscrow.visible s)) := by
  intro h
  have hbad :
      (CayleyDicksonQuaternion.Block.first : SheetBlock) =
        CayleyDicksonQuaternion.Block.second :=
    h Flux.neg (positiveFrame, CayleyDicksonQuaternion.Block.first)
      (by simp [DistinctFrame, positiveFrame])
  cases hbad

/-- Concrete non-implication: Axiom 6, exact escrow, and total-functional
    dynamics can all hold without orientation equivariance. -/
theorem escrow_and_axiom6_do_not_force_sheet_flip :
    TriadicClosure triadicCompletion ∧
    Function.Bijective frameSheetEscrow.decompose ∧
    Axiom7 (admissibleFrameSheetLaw Flux.neg) ∧
    (∀ a : Flux, TotalFunctional (hiddenStepLaw a)) ∧
    ¬ (∀ (a : Flux) (s : FrameSheetState), DistinctFrame s.1 →
      frameSheetEscrow.visible (hiddenTriadicStep a s) =
        sheetFlip (frameSheetEscrow.visible s)) := by
  exact ⟨completion_satisfies_axiom6,
    frameSheetEscrow_bijective,
    frameSheetModel_axiom7 Flux.neg,
    hiddenStep_totalFunctional,
    hiddenStep_not_equivariant⟩

/-! ## The precise sufficient condition for a projected sheet readout -/

/-- If an embedded triadic action is respected by the complete dynamics,
    and the observed transition distinguishes every generating move,
    then the induced readout is equivariant. It is NOT a consequence of
    exact reconstruction alone. -/
theorem projection_detection_implies_equivariance
    (I : OMBTProjectionInterface.Interface)
    (embed : FluxFrame → I.SourceState)
    (step : Flux → I.SourceState → I.SourceState)
    (readSheet : I.VisibleState → SheetBlock)
    (hstep : ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
      embed (moveFrame triadicCompletion a p) =
        step a (embed p))
    (hdetect : ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
      readSheet (I.visible (step a (embed p))) ≠
        readSheet (I.visible (embed p))) :
    OrientationEquivariant
      (fun p => readSheet (I.visible (embed p))) := by
  apply (detects_moves_iff_equivariant
    (fun p => readSheet (I.visible (embed p)))).mp
  intro a p hp
  change
    readSheet (I.visible (embed (moveFrame triadicCompletion a p))) ≠
      readSheet (I.visible (embed p))
  rw [hstep a p hp]
  exact hdetect a p hp

/-- Consequently, any such detectable projection is forced to be the
    canonical orientation readout, up to global sheet relabeling. -/
theorem projection_detection_classification
    (I : OMBTProjectionInterface.Interface)
    (embed : FluxFrame → I.SourceState)
    (step : Flux → I.SourceState → I.SourceState)
    (readSheet : I.VisibleState → SheetBlock)
    (hstep : ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
      embed (moveFrame triadicCompletion a p) =
        step a (embed p))
    (hdetect : ∀ (a : Flux) (p : FluxFrame), DistinctFrame p →
      readSheet (I.visible (step a (embed p))) ≠
        readSheet (I.visible (embed p))) :
    (∀ p : FluxFrame, DistinctFrame p →
      readSheet (I.visible (embed p)) = orientationBlock p) ∨
    (∀ p : FluxFrame, DistinctFrame p →
      readSheet (I.visible (embed p)) =
        swapReadout orientationBlock p) := by
  exact equivariant_readout_classification _
    (projection_detection_implies_equivariance
      I embed step readSheet hstep hdetect)

end KTLean.Riemann

#print axioms KTLean.Riemann.detects_moves_iff_equivariant
#print axioms KTLean.Riemann.detecting_readout_classification
#print axioms KTLean.Riemann.canonical_orientation_detects_moves
#print axioms KTLean.Riemann.frameSheetEscrow_roundtrip
#print axioms KTLean.Riemann.frameSheetEscrow_bijective
#print axioms KTLean.Riemann.hiddenStep_decompose_commutes
#print axioms KTLean.Riemann.coupledStep_decompose_commutes
#print axioms KTLean.Riemann.hiddenStep_involutive
#print axioms KTLean.Riemann.coupledStep_involutive
#print axioms KTLean.Riemann.hiddenStep_totalFunctional
#print axioms KTLean.Riemann.coupledStep_totalFunctional
#print axioms KTLean.Riemann.frameSheetModel_axiom7
#print axioms KTLean.Riemann.hiddenStep_not_equivariant
#print axioms KTLean.Riemann.escrow_and_axiom6_do_not_force_sheet_flip
#print axioms KTLean.Riemann.projection_detection_implies_equivariance
#print axioms KTLean.Riemann.projection_detection_classification
