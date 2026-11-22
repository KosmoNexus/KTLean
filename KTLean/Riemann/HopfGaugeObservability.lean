import KTLean.Riemann.LocalityObservabilityGap
import KTLean.HopfProjection
import Mathlib.Tactic

/-!
# Module 15 — Hopf Gauge Observability

Formal status: concrete geometric obstruction to universal motion detection.

The existing KTLean Hopf projection maps a normalized two-component complex
spinor (S^3) to a visible unit vector (S^2). Its established phase-invariance
theorem states that a common unit-complex phase is invisible.

Here we exhibit the phase -1 as a reversible, genuinely nonidentity motion
on normalized spinors that is invisible under the actual Hopf map.

This refines Modules 13–14: requiring every complete-state change to be
visible is too strong for a geometric projection with gauge fibers.
Any future "faithful observability" condition must specify which motions
are physical and which are gauge, and prove its compatibility with the
particular KT projection.

This is the existing S^3 -> S^2 Hopf model, not a derivation of KT's
proposed 8D -> 4D projection. The Hopf fibers are not yet characterized
as exactly the phase orbits in KTLean. No RH assertion is used or proved.
-/

namespace KTLean.Riemann

abbrev HopfState := SpinorClosure.NormalizedSpinor
abbrev HopfOutput := HopfProjection.UnitTwoSphere

/-- The unit complex phase -1. -/
def minusUnitPhase : HopfProjection.UnitPhase :=
  ⟨(-1 : ℂ), by norm_num [Complex.normSq]⟩

/-- Two distinct normalized spinors related by the phase -1. -/
def northSpinor : HopfState :=
  ⟨⟨(1 : ℂ), 0⟩, by
    norm_num [SpinorClosure.normSq, Complex.normSq]⟩

def antipodalSpinor : HopfState :=
  ⟨⟨(-1 : ℂ), 0⟩, by
    norm_num [SpinorClosure.normSq, Complex.normSq]⟩

/-- The phase -1 sends the first normalized spinor to the second. -/
theorem minus_phase_north :
    HopfProjection.phaseActNormalized minusUnitPhase northSpinor =
      antipodalSpinor := by
  apply Subtype.ext
  change
    (⟨(-1 : ℂ) * 1, (-1 : ℂ) * 0⟩ : SpinorClosure.WeylSpinor) =
      (⟨(-1 : ℂ), 0⟩ : SpinorClosure.WeylSpinor)
  simp

/-- The two normalized spinors are distinct. -/
theorem antipodal_spinors_distinct :
    northSpinor ≠ antipodalSpinor := by
  intro h
  have hre := congrArg (fun z : HopfState => z.1.upper.re) h
  norm_num [northSpinor, antipodalSpinor] at hre

/-- Phase -1 is an involution on ALL normalized spinors. -/
theorem minus_phase_involutive (ψ : HopfState) :
    HopfProjection.phaseActNormalized minusUnitPhase
      (HopfProjection.phaseActNormalized minusUnitPhase ψ) = ψ := by
  apply Subtype.ext
  rcases ψ with ⟨⟨upper, lower⟩, hnorm⟩
  change
    (⟨(-1 : ℂ) * ((-1 : ℂ) * upper),
       (-1 : ℂ) * ((-1 : ℂ) * lower)⟩ : SpinorClosure.WeylSpinor) =
      (⟨upper, lower⟩ : SpinorClosure.WeylSpinor)
  simp

/-- The minus-phase involution genuinely moves at least one state. -/
theorem minus_phase_moves_north :
    HopfProjection.phaseActNormalized minusUnitPhase northSpinor ≠
      northSpinor := by
  rw [minus_phase_north]
  exact antipodal_spinors_distinct.symm

/-- All common unit phases are invisible under the existing Hopf map. -/
theorem every_phase_invisible
    (u : HopfProjection.UnitPhase) (ψ : HopfState) :
    HopfProjection.hopfVisible
        (HopfProjection.phaseActNormalized u ψ) =
      HopfProjection.hopfVisible ψ := by
  exact HopfProjection.hopfVisible_phaseAct u ψ

/-- A concrete fiber contains two distinct normalized spinors. -/
theorem hopf_fiber_contains_distinct_states :
    ∃ x y : HopfState,
      x ≠ y ∧
      HopfProjection.hopfVisible x = HopfProjection.hopfVisible y := by
  refine ⟨northSpinor, antipodalSpinor,
    antipodal_spinors_distinct, ?_⟩
  rw [← minus_phase_north]
  exact (every_phase_invisible minusUnitPhase northSpinor).symm

/-- In particular, the visible Hopf map is not injective. -/
theorem hopf_visible_noninjective :
    ¬ Function.Injective HopfProjection.hopfVisible := by
  intro hinj
  rcases hopf_fiber_contains_distinct_states with
    ⟨x, y, hxy, hvisible⟩
  exact hxy (hinj hvisible)

/-- Universal motion detection means every changed state changes its image. -/
def DetectsEveryMotion {S : Type*} {V : Type*}
    (observe : S → V) (step : S → S) : Prop :=
  ∀ x, step x ≠ x → observe (step x) ≠ observe x

/-- A globally invisible step that moves even one state cannot be detected. -/
theorem invisible_motion_obstructs_detection
    {S : Type*} {V : Type*}
    (observe : S → V) (step : S → S)
    (hinvisible : ∀ x, observe (step x) = observe x)
    (hmoves : ∃ x, step x ≠ x) :
    ¬ DetectsEveryMotion observe step := by
  intro hdetect
  rcases hmoves with ⟨x, hx⟩
  exact (hdetect x hx) (hinvisible x)

/-- The geometric Hopf projection cannot detect all phase-generated motion. -/
theorem hopf_not_motion_faithful :
    ¬ DetectsEveryMotion HopfProjection.hopfVisible
      (HopfProjection.phaseActNormalized minusUnitPhase) := by
  apply invisible_motion_obstructs_detection
  · exact every_phase_invisible minusUnitPhase
  · exact ⟨northSpinor, minus_phase_moves_north⟩

/-- An actual reversible, globally invisible, nontrivial transformation. -/
theorem hopf_reversible_silent_motion :
    ∃ step : HopfState → HopfState,
      (∀ ψ, step (step ψ) = ψ) ∧
      (∀ ψ, HopfProjection.hopfVisible (step ψ) =
        HopfProjection.hopfVisible ψ) ∧
      (∃ ψ, step ψ ≠ ψ) := by
  refine ⟨HopfProjection.phaseActNormalized minusUnitPhase,
    ?_, ?_, ?_⟩
  · exact minus_phase_involutive
  · exact every_phase_invisible minusUnitPhase
  · exact ⟨northSpinor, minus_phase_moves_north⟩

/-- Phase-related states: only the forward containment in a Hopf fiber
    is established here; the converse needs a separate geometric proof. -/
def PhaseRelated (x y : HopfState) : Prop :=
  ∃ u : HopfProjection.UnitPhase,
    HopfProjection.phaseActNormalized u x = y

/-- Any two spinors related by a unit phase have the same Hopf output. -/
theorem phase_related_same_visible
    {x y : HopfState} (h : PhaseRelated x y) :
    HopfProjection.hopfVisible x = HopfProjection.hopfVisible y := by
  rcases h with ⟨u, hu⟩
  rw [← hu]
  exact (every_phase_invisible u x).symm

/-- The concrete antipodal pair is phase-related. -/
theorem north_antipode_phase_related :
    PhaseRelated northSpinor antipodalSpinor := by
  exact ⟨minusUnitPhase, minus_phase_north⟩

/-- The visible quotient of the Hopf map identifies every phase step. -/
def hopfLocalView : KTLean.LocalView HopfState HopfOutput where
  observe := HopfProjection.hopfVisible

theorem phase_preserves_observation_class
    (u : HopfProjection.UnitPhase) (ψ : HopfState) :
    hopfLocalView.classOf (HopfProjection.phaseActNormalized u ψ) =
      hopfLocalView.classOf ψ := by
  apply Quotient.sound
  exact every_phase_invisible u ψ

end KTLean.Riemann

#print axioms KTLean.Riemann.minus_phase_north
#print axioms KTLean.Riemann.antipodal_spinors_distinct
#print axioms KTLean.Riemann.minus_phase_involutive
#print axioms KTLean.Riemann.minus_phase_moves_north
#print axioms KTLean.Riemann.every_phase_invisible
#print axioms KTLean.Riemann.hopf_fiber_contains_distinct_states
#print axioms KTLean.Riemann.hopf_visible_noninjective
#print axioms KTLean.Riemann.invisible_motion_obstructs_detection
#print axioms KTLean.Riemann.hopf_not_motion_faithful
#print axioms KTLean.Riemann.hopf_reversible_silent_motion
#print axioms KTLean.Riemann.phase_related_same_visible
#print axioms KTLean.Riemann.phase_preserves_observation_class
