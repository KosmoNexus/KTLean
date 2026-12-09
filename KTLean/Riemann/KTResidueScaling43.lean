import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-!
# Riemann Module 43 — Zeta residues and scaling of projected histories

The arithmetic scale is the positive real variable in the explicit-formula
mode `x ^ ρ`. A Tkairos application must identify how an operation on histories
acts on this scale. The classical result compares the residues at x = 1 and x = 2.
-/

namespace KTLean.Riemann.KTResidueScaling43

open Filter
open scoped Topology

/-- The three zero hypotheses in Mathlib's statement of RH. -/
def NontrivialZetaZero (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1

/-- Multiplying the logarithmic derivative by its local parameter recovers the zero order. -/
private theorem logDeriv_residue_of_order {f : ℂ → ℂ} {ρ : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f ρ) (hm : analyticOrderAt f ρ = m) :
    Tendsto (fun s : ℂ => (s - ρ) * logDeriv f s) (𝓝[≠] ρ) (𝓝 (m : ℂ)) := by
  obtain ⟨g, hg, hg0, hfac⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  have hfg : f =ᶠ[𝓝 ρ] (fun s : ℂ => (s - ρ)^m * g s) := by
    exact hfac.mono fun s hs => by simpa only [smul_eq_mul] using hs
  have hquot : ContinuousAt (logDeriv g) ρ :=
    hg.deriv.continuousAt.div hg.continuousAt hg0
  have hreg : ContinuousAt (fun s : ℂ => (m : ℂ) + (s - ρ) * logDeriv g s) ρ :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hquot)
  have hlim : Tendsto (fun s : ℂ => (m : ℂ) + (s - ρ) * logDeriv g s)
      (𝓝[≠] ρ) (𝓝 (m : ℂ)) := by
    simpa using hreg.tendsto.mono_left (nhdsWithin_le_nhds (s := {ρ}ᶜ))
  apply hlim.congr'
  have hpunct : ∀ᶠ s in 𝓝[≠] ρ, s ≠ ρ := self_mem_nhdsWithin
  filter_upwards [hpunct, hfg.filter_mono nhdsWithin_le_nhds,
    hfg.deriv.filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds] with s hs he hd hga hgz
  have hfacLog : logDeriv f s = logDeriv (fun z : ℂ => (z - ρ)^m * g z) s := by
    simp only [logDeriv_apply]
    rw [hd, he]
  have hsub : s - ρ ≠ 0 := sub_ne_zero.mpr hs
  have hsubDeriv : deriv (fun z : ℂ => z - ρ) s = 1 :=
    ((hasDerivAt_id s).sub_const ρ).deriv
  rw [hfacLog, logDeriv_mul (f := fun z : ℂ => (z - ρ)^m) (g := g) s
    (pow_ne_zero m hsub) hgz (by fun_prop) hga.differentiableAt,
    logDeriv_fun_pow (f := fun z : ℂ => z - ρ) (by fun_prop),
    logDeriv_apply (fun z : ℂ => z - ρ), hsubDeriv]
  field_simp [hsub]

/-- Zeta has finite order everywhere off its pole, by connectedness and its value at zero. -/
private theorem zeta_order_finite {ρ : ℂ} (hρ : ρ ≠ 1) : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have hzero : analyticOrderAt riemannZeta (0 : ℂ) = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (by rw [riemannZeta_zero]; norm_num))
  exact analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    hpc (by simp : (0 : ℂ) ∈ ({1}ᶜ : Set ℂ)) hρ (by rw [hzero]; simp)

private theorem ne_zero_of_zeta_zero {ρ : ℂ} (hzero : riemannZeta ρ = 0) : ρ ≠ 0 := by
  rintro rfl
  rw [riemannZeta_zero] at hzero
  norm_num at hzero

/-- Contribution per distinct zeta zero, including its multiplicity. -/
noncomputable def perronResidue (ρ : ℂ) (x : ℝ) : ℂ :=
  -(analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ

/-- Local contribution of a zero of any multiplicity to the Perron integrand. -/
theorem zeta_perron_residue {ρ : ℂ} (hρ : ρ ≠ 1) (hzero : riemannZeta ρ = 0)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℂ => (s - ρ) * (-(logDeriv riemannZeta s) * (x : ℂ)^s / s))
      (𝓝[≠] ρ) (𝓝 (perronResidue ρ x)) := by
  have hr := ne_zero_of_zeta_zero hzero
  have hlog := logDeriv_residue_of_order (analyticOn_riemannZeta ρ hρ)
    (Nat.cast_analyticOrderNatAt (zeta_order_finite hρ)).symm
  have hc : ContinuousAt (fun s : ℂ => (x : ℂ)^s / s) ρ :=
    (continuousAt_const_cpow (Complex.ofReal_ne_zero.mpr hx.ne')).div continuousAt_id hr
  simpa only [perronResidue, div_eq_mul_inv, neg_mul, mul_neg, mul_assoc] using
    hlog.neg.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)

/-- Doubling the scale of x ^ ρ multiplies its squared amplitude by two
exactly when the real part of ρ is one half. -/
theorem double_energy_iff_on_line (ρ : ℂ) :
    ‖(2 : ℂ) ^ ρ‖ ^ 2 = 2 ↔ ρ.re = 1 / 2 := by
  have hnorm : ‖(2 : ℂ) ^ ρ‖ = (2 : ℝ) ^ ρ.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (x := (2 : ℝ)) (by norm_num) ρ
  calc
    ‖(2 : ℂ) ^ ρ‖ ^ 2 = 2 ↔
        (2 : ℝ) ^ (ρ.re * 2) = (2 : ℝ) ^ (1 : ℝ) := by
          rw [hnorm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two, Real.rpow_one]
    _ ↔ ρ.re * 2 = 1 := Real.rpow_right_inj (by norm_num) (by norm_num)
    _ ↔ ρ.re = 1 / 2 := by constructor <;> intro h <;> linarith

/-- The same test on the actual residues, with the order and denominator
retained. Comparing scales cancels their common, nonzero contribution. -/
theorem residue_doubling_iff_on_line {ρ : ℂ} (hz : NontrivialZetaZero ρ) :
    ‖perronResidue ρ 2‖ ^ 2 = 2 * ‖perronResidue ρ 1‖ ^ 2 ↔ ρ.re = 1 / 2 := by
  have hm : analyticOrderNatAt riemannZeta ρ ≠ 0 := by
    intro h
    have hc := Nat.cast_analyticOrderNatAt (zeta_order_finite hz.2.2)
    rw [h, Nat.cast_zero] at hc
    exact (analyticOrderAt_ne_zero.mpr ⟨analyticOn_riemannZeta ρ hz.2.2, hz.1⟩) hc.symm
  have hbase : perronResidue ρ 1 ≠ 0 := by
    have hcast : (analyticOrderNatAt riemannZeta ρ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simpa [perronResidue] using
      (div_ne_zero (neg_ne_zero.mpr hcast) (ne_zero_of_zeta_zero hz.1))
  have hscale : perronResidue ρ 2 = (2 : ℂ) ^ ρ * perronResidue ρ 1 := by
    simp [perronResidue]
    ring
  rw [hscale, norm_mul, mul_pow]
  exact (mul_left_inj' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hbase))).trans
    (double_energy_iff_on_line ρ)

/-- RH written solely in terms of the residues at two positive scales. -/
theorem rh_iff_residue_doubling :
    RiemannHypothesis ↔ ∀ ρ, NontrivialZetaZero ρ →
      ‖perronResidue ρ 2‖ ^ 2 = 2 * ‖perronResidue ρ 1‖ ^ 2 := by
  constructor
  · intro h ρ hz
    exact (residue_doubling_iff_on_line hz).mpr (h ρ hz.1 hz.2.1 hz.2.2)
  · intro h ρ hz ht hp
    exact (residue_doubling_iff_on_line ⟨hz, ht, hp⟩).mp (h ρ ⟨hz, ht, hp⟩)

/-- A projected mode has a nonzero amplitude somewhere and transforms
by the specified complex factor at every integer dilation b ≥ 2. -/
def CarriesExponent {History : Type*} (dilate : ℕ → History → History)
    (amplitude : History → ℂ) (ρ : ℂ) : Prop :=
  (∃ w, amplitude w ≠ 0) ∧
    ∀ (b : ℕ), 2 ≤ b → ∀ w, amplitude (dilate b w) = (b : ℂ) ^ ρ * amplitude w

/-- The inputs for applying the result to a proposed KT construction.
The squared amplitude law is required of its own modes. Coverage must
connect every classical nontrivial zero to one of those modes. -/
theorem rh_of_projected_modes {History Mode : Type*}
    (dilate : ℕ → History → History) (amplitude : Mode → History → ℂ)
    (energy : ∀ m w, ‖amplitude m (dilate 2 w)‖ ^ 2 = 2 * ‖amplitude m w‖ ^ 2)
    (coverage : ∀ ρ, NontrivialZetaZero ρ →
      ∃ m, CarriesExponent dilate (amplitude m) ρ) :
    RiemannHypothesis := by
  intro ρ hz ht hp
  apply (double_energy_iff_on_line ρ).mp
  obtain ⟨m, ⟨w, hw⟩, hmode⟩ := coverage ρ ⟨hz, ht, hp⟩
  have h := energy m w
  rw [hmode 2 (by decide) w, norm_mul, mul_pow] at h
  exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)) h

/-- A two-step return on the full state rules out any nonzero observable
whose squared amplitude doubles under that same operation. -/
theorem involution_forces_zero {History : Type*} {step : History → History}
    (returns : Function.Involutive step) (amplitude : History → ℂ)
    (energy : ∀ w, ‖amplitude (step w)‖ ^ 2 = 2 * ‖amplitude w‖ ^ 2) (w : History) :
    amplitude w = 0 := by
  have twice := energy (step w)
  rw [returns w, energy w] at twice
  by_contra h
  have hp : 0 < ‖amplitude w‖ ^ 2 := pow_pos (norm_pos_iff.mpr h) 2
  linarith

end KTLean.Riemann.KTResidueScaling43

open KTLean.Riemann.KTResidueScaling43

#print axioms zeta_perron_residue
#print axioms rh_iff_residue_doubling
#print axioms rh_of_projected_modes
#print axioms involution_forces_zero
