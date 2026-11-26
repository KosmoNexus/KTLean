import KTLean.Riemann.HopfGaugeObservability
import Mathlib.Tactic

/-!
# Module 16 — Exact Fibers of the Complex Hopf Projection

Formal status: proposed geometric fiber classification.

For normalized complex spinors x and y, equality of Hopf images should be
exactly equivalence under the common unit-complex phase action. This file
proves the forward direction by constructing the phase explicitly from the
Hermitian inner product of the two spinors.

The proof uses `star` rather than `Complex.conj`, which is not available
under that name in the project's Lean toolchain. It does not require a
separate determinant lemma or any division into zero-coordinate cases.

This theorem concerns the complex Hopf map S^3 -> S^2. It does not establish
the quaternionic Hopf map S^7 -> S^4, KT's 8D-to-4D physical projection,
or the Riemann Hypothesis.
-/

namespace KTLean.Riemann

/-! ## Constructing the unique common unit phase -/

/-- Normalized complex pairs with equal upper-coordinate squared norms
    and equal Hermitian cross terms differ by a common unit phase. -/
private theorem align_complex_pairs
    (a b c d : ℂ)
    (hnab : Complex.normSq a + Complex.normSq b = 1)
    (hncd : Complex.normSq c + Complex.normSq d = 1)
    (hna : Complex.normSq a = Complex.normSq c)
    (hcross : a * star b = c * star d) :
    ∃ u : HopfProjection.UnitPhase,
      u.1 * a = c ∧ u.1 * b = d := by

  have hnb : Complex.normSq b = Complex.normSq d := by
    linarith

  -- Conjugating the cross-term identity gives its reverse form.
  have hcross_reverse : b * star a = d * star c := by
    have hs := congrArg (fun z : ℂ => star z) hcross
    simpa only [star_mul, star_star] using hs

  have hpa : (star a : ℂ) * a = (Complex.normSq a : ℂ) := by
    exact (Complex.normSq_eq_conj_mul_self).symm
  have hpb : (star b : ℂ) * b = (Complex.normSq b : ℂ) := by
    exact (Complex.normSq_eq_conj_mul_self).symm
  have hpc : c * star c = (Complex.normSq c : ℂ) := by
    exact Complex.mul_conj c
  have hpd : d * star d = (Complex.normSq d : ℂ) := by
    exact Complex.mul_conj d

  have had : Complex.normSq a + Complex.normSq d = (1 : ℝ) := by
    rw [← hnb]
    exact hnab
  have hcb : Complex.normSq c + Complex.normSq b = (1 : ℝ) := by
    rw [hnb]
    exact hncd
  have hadc : (Complex.normSq a : ℂ) + (Complex.normSq d : ℂ) = 1 := by
    exact_mod_cast had
  have hcbc : (Complex.normSq c : ℂ) + (Complex.normSq b : ℂ) = 1 := by
    exact_mod_cast hcb

  -- The proposed phase is the complex Hermitian inner product.
  let u : ℂ := c * star a + d * star b

  have hua : u * a = c := by
    dsimp [u]
    calc
      (c * star a + d * star b) * a =
          c * (star a * a) + d * (a * star b) := by ring
      _ = c * (Complex.normSq a : ℂ) + d * (c * star d) := by
        rw [hpa, hcross]
      _ = c * ((Complex.normSq a : ℂ) + (Complex.normSq d : ℂ)) := by
        rw [← hpd]
        ring
      _ = c := by rw [hadc]; ring

  have hub : u * b = d := by
    dsimp [u]
    calc
      (c * star a + d * star b) * b =
          c * (b * star a) + d * (star b * b) := by ring
      _ = c * (d * star c) + d * (Complex.normSq b : ℂ) := by
        rw [hcross_reverse, hpb]
      _ = d * ((Complex.normSq c : ℂ) + (Complex.normSq b : ℂ)) := by
        rw [← hpc]
        ring
      _ = d := by rw [hcbc]; ring

  have hunit_mul :
      Complex.normSq u *
          (Complex.normSq a + Complex.normSq b) = 1 := by
    calc
      Complex.normSq u * (Complex.normSq a + Complex.normSq b) =
          Complex.normSq (u * a) + Complex.normSq (u * b) := by
            rw [Complex.normSq_mul, Complex.normSq_mul]
            ring
      _ = Complex.normSq c + Complex.normSq d := by rw [hua, hub]
      _ = 1 := hncd

  have hunit : Complex.normSq u = 1 := by
    simpa only [hnab, mul_one] using hunit_mul

  exact ⟨⟨u, hunit⟩, hua, hub⟩

/-! ## Hopf fibers are precisely common-phase orbits -/

/-- Converse of the phase-invariance theorem from Module 15. -/
theorem same_hopf_implies_phase_related
    (x y : HopfState)
    (h : HopfProjection.hopfVisible x = HopfProjection.hopfVisible y) :
    PhaseRelated x y := by

  rcases x with ⟨⟨a, b⟩, hnx⟩
  rcases y with ⟨⟨c, d⟩, hny⟩

  change Complex.normSq a + Complex.normSq b = 1 at hnx
  change Complex.normSq c + Complex.normSq d = 1 at hny

  have hx :
      2 * (a.re * b.re + a.im * b.im) =
        2 * (c.re * d.re + c.im * d.im) := by
    exact congrArg (fun p : HopfOutput => p.1.x) h

  have hy :
      2 * (a.im * b.re - a.re * b.im) =
        2 * (c.im * d.re - c.re * d.im) := by
    exact congrArg (fun p : HopfOutput => p.1.y) h

  have hz :
      Complex.normSq a - Complex.normSq b =
        Complex.normSq c - Complex.normSq d := by
    exact congrArg (fun p : HopfOutput => p.1.z) h

  have hna : Complex.normSq a = Complex.normSq c := by
    linarith only [hnx, hny, hz]

  have hcross : a * star b = c * star d := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.mul_re, mul_neg,
        sub_neg_eq_add]
      linarith only [hx]
    · simp only [Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.mul_im, mul_neg]
      linarith only [hy]
  obtain ⟨u, hua, hub⟩ :=
    align_complex_pairs a b c d hnx hny hna hcross
  refine ⟨u, ?_⟩
  apply Subtype.ext
  change (⟨u.1 * a, u.1 * b⟩ : SpinorClosure.WeylSpinor) = ⟨c, d⟩
  rw [hua, hub]

/-- Exact criterion for equality of visible Hopf states. -/
theorem hopf_visible_eq_iff_phase_related
    (x y : HopfState) :
    HopfProjection.hopfVisible x = HopfProjection.hopfVisible y ↔
      PhaseRelated x y := by
  constructor
  · exact same_hopf_implies_phase_related x y
  · exact phase_related_same_visible

/-- Observational quotient classes coincide exactly with phase orbits. -/
theorem hopf_class_eq_iff_phase_related
    (x y : HopfState) :
    hopfLocalView.classOf x = hopfLocalView.classOf y ↔
      PhaseRelated x y := by
  constructor
  · intro h
    apply same_hopf_implies_phase_related
    exact Quotient.exact h
  · intro h
    apply Quotient.sound
    exact phase_related_same_visible h

/-! ## Freeness and uniqueness of the phase action -/

/-- If two unit phases produce the same normalized spinor, they coincide. -/
theorem phase_action_free
    (u v : HopfProjection.UnitPhase) (x : HopfState)
    (h : HopfProjection.phaseActNormalized u x =
      HopfProjection.phaseActNormalized v x) :
    u = v := by
  have hu : u.1 * x.1.upper = v.1 * x.1.upper :=
    congrArg (fun z : HopfState => z.1.upper) h
  have hl : u.1 * x.1.lower = v.1 * x.1.lower :=
    congrArg (fun z : HopfState => z.1.lower) h
  by_cases hupper : x.1.upper = 0
  · have hlower : x.1.lower ≠ 0 := by
      intro hzero
      have hn := x.2
      simp [SpinorClosure.normSq, hupper, hzero] at hn
    apply Subtype.ext
    exact mul_right_cancel₀ hlower hl
  · apply Subtype.ext
    exact mul_right_cancel₀ hupper hu

/-- Any two normalized spinors in the same Hopf fiber have one unique phase. -/
theorem unique_phase_between_spinors
    (x y : HopfState)
    (h : HopfProjection.hopfVisible x = HopfProjection.hopfVisible y) :
    ∃! u : HopfProjection.UnitPhase,
      HopfProjection.phaseActNormalized u x = y := by
  rcases same_hopf_implies_phase_related x y h with ⟨u, hu⟩
  refine ⟨u, hu, ?_⟩
  intro v hv
  exact phase_action_free v u x (hv.trans hu.symm)

end KTLean.Riemann

#print axioms KTLean.Riemann.same_hopf_implies_phase_related
#print axioms KTLean.Riemann.hopf_visible_eq_iff_phase_related
#print axioms KTLean.Riemann.hopf_class_eq_iff_phase_related
#print axioms KTLean.Riemann.phase_action_free
#print axioms KTLean.Riemann.unique_phase_between_spinors
