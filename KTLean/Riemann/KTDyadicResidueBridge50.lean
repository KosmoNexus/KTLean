import KTLean.Riemann.KTResidueScaling43
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Module 50, analytic part — Dyadic residue bounds and reflection

This file proves the growth-and-reflection capstone for the ACTUAL
Mathlib zeta function. Every nontrivial zero has a nonzero Perron
residue coefficient. A uniform squared bound `C * 2^n` at scales `2^n`
forces its real part to be at most one half. Classical zero reflection
then gives RH if that bound is supplied for every nontrivial zero.

The bound is NOT asserted here. `rh_of_norm_controlled_readouts` keeps
the arithmetic correspondence and uniform observation estimate explicit.
No new axiom, assumed zero location, or RH proof is introduced.

The companion `KTSpinorReadoutBound50` proves concrete KT readout bounds.
Its import chain now avoids the legacy root-level `Orientation` in
KTLean.Flux. Module 53 imports both developments together and proves
the concrete conditional capstone without that name collision.
-/

namespace KTLean.Riemann.KTDyadicResidueBridge50

open KTLean.Riemann.KTResidueScaling43

theorem nontrivialZero_ne_zero {ρ : ℂ} (hz : NontrivialZetaZero ρ) : ρ ≠ 0 := by
  intro h
  have hzero := hz.1
  rw [h, riemannZeta_zero] at hzero
  norm_num at hzero

theorem nontrivialZero_gamma_ne_zero {ρ : ℂ} (hz : NontrivialZetaZero ρ) :
    Complex.Gammaℝ ρ ≠ 0 := by
  intro hgamma
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hgamma
  cases n with
  | zero => exact nontrivialZero_ne_zero hz (by simpa using hn)
  | succ n =>
      exact hz.2.1 ⟨n, by simpa only [Nat.cast_succ, neg_mul] using hn⟩

/-- The genuine classical nontrivial-zero predicate is closed under reflection. -/
theorem nontrivialZero_reflect {ρ : ℂ} (hz : NontrivialZetaZero ρ) :
    NontrivialZetaZero (1 - ρ) := by
  have hr0 := nontrivialZero_ne_zero hz
  have hgamma := nontrivialZero_gamma_ne_zero hz
  have hcompleted : completedRiemannZeta ρ = 0 := by
    by_contra hcompleted
    exact (div_ne_zero hcompleted hgamma)
      ((riemannZeta_def_of_ne_zero hr0).symm.trans hz.1)
  have href0 : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hz.2.2.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [riemannZeta_def_of_ne_zero href0,
      completedRiemannZeta_one_sub, hcompleted, zero_div]
  · rintro ⟨n, hn⟩
    have hreal := congrArg Complex.re hn
    norm_num [Complex.mul_re] at hreal
    have hnat : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlarge : 1 < ρ.re := by nlinarith
    exact (riemannZeta_ne_zero_of_one_lt_re hlarge) hz.1
  · intro h
    apply hr0
    linear_combination -h

/-- The zero multiplicity is finite and positive, so the base residue is nonzero. -/
theorem perronResidue_one_ne_zero {ρ : ℂ} (hz : NontrivialZetaZero ρ) :
    perronResidue ρ 1 ≠ 0 := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have hzero : analyticOrderAt riemannZeta (0 : ℂ) = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (by rw [riemannZeta_zero]; norm_num))
  have hfinite : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
    analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
      hpc (by simp : (0 : ℂ) ∈ ({1}ᶜ : Set ℂ)) hz.2.2
      (by rw [hzero]; simp)
  have hm : analyticOrderNatAt riemannZeta ρ ≠ 0 := by
    intro h
    have hc := Nat.cast_analyticOrderNatAt hfinite
    rw [h, Nat.cast_zero] at hc
    exact (analyticOrderAt_ne_zero.mpr
      ⟨analyticOn_riemannZeta ρ hz.2.2, hz.1⟩) hc.symm
  have hcast : (analyticOrderNatAt riemannZeta ρ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hm
  simpa [perronResidue] using
    (div_ne_zero (neg_ne_zero.mpr hcast) (nontrivialZero_ne_zero hz))

/-- Positive dyadic arguments avoid the branch ambiguity of general complex powers. -/
theorem perronResidue_dyadic (ρ : ℂ) (n : ℕ) :
    perronResidue ρ ((2 : ℝ) ^ n) =
      ((2 : ℂ) ^ ρ) ^ n * perronResidue ρ 1 := by
  have hpow : (((2 : ℝ) ^ n : ℝ) : ℂ) ^ ρ = ((2 : ℂ) ^ ρ) ^ n := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat, Nat.cast_ofNat] using
      (Complex.natCast_cpow_natCast_mul 2 n ρ).symm.trans
        (Complex.cpow_nat_mul (2 : ℂ) n ρ)
  simp only [perronResidue, hpow, Complex.ofReal_one, Complex.one_cpow]
  ring

theorem perronResidue_dyadic_energy (ρ : ℂ) (n : ℕ) :
    ‖perronResidue ρ ((2 : ℝ) ^ n)‖ ^ 2 =
      (‖(2 : ℂ) ^ ρ‖ ^ 2) ^ n * ‖perronResidue ρ 1‖ ^ 2 := by
  rw [perronResidue_dyadic, norm_mul, norm_pow, mul_pow, pow_right_comm]

/-- Uniform boundedness of geometric powers excludes a base larger than one. -/
theorem base_le_one_of_power_bound {r C : ℝ} (h : ∀ n : ℕ, r ^ n ≤ C) :
    r ≤ 1 := by
  by_contra hr
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (lt_of_not_ge hr)
  exact (not_lt_of_ge (h n)) hn

/-- A convenient purely real version with a nonzero initial squared amplitude. -/
theorem gain_le_two_of_dyadic_bound {gain initial C : ℝ}
    (hinit : 0 < initial)
    (h : ∀ n : ℕ, gain ^ n * initial ≤ C * (2 : ℝ) ^ n) :
    gain ≤ 2 := by
  have hratio : ∀ n : ℕ, (gain / 2) ^ n ≤ C / initial := by
    intro n
    apply (le_div_iff₀ hinit).2
    rw [div_pow, div_mul_eq_mul_div]
    exact (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) n)).2 (h n)
  have hle := base_le_one_of_power_bound hratio
  have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hle
  linarith

/-- The dyadic multiplier bound is precisely the closed left critical half-plane. -/
theorem multiplier_energy_le_two_iff (ρ : ℂ) :
    ‖(2 : ℂ) ^ ρ‖ ^ 2 ≤ 2 ↔ ρ.re ≤ 1 / 2 := by
  have hnorm : ‖(2 : ℂ) ^ ρ‖ = (2 : ℝ) ^ ρ.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos
      (x := (2 : ℝ)) (by norm_num) ρ
  have hpow : (2 : ℝ) ^ (ρ.re * 2) = ((2 : ℝ) ^ ρ.re) ^ 2 := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  calc
    ‖(2 : ℂ) ^ ρ‖ ^ 2 ≤ 2 ↔
        (2 : ℝ) ^ (ρ.re * 2) ≤ (2 : ℝ) ^ (1 : ℝ) := by
          rw [hnorm, hpow, Real.rpow_one]
    _ ↔ ρ.re * 2 ≤ 1 :=
      Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)
    _ ↔ ρ.re ≤ 1 / 2 := by constructor <;> intro h <;> linarith

/-- The constant can depend on the zero, but cannot depend on the scale index. -/
def HasDyadicResidueBound (ρ : ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    ‖perronResidue ρ ((2 : ℝ) ^ n)‖ ^ 2 ≤ C * (2 : ℝ) ^ n

theorem re_le_half_of_dyadic_residue_bound {ρ : ℂ}
    (hz : NontrivialZetaZero ρ) (hbound : HasDyadicResidueBound ρ) :
    ρ.re ≤ 1 / 2 := by
  obtain ⟨C, _, hC⟩ := hbound
  apply (multiplier_energy_le_two_iff ρ).mp
  apply gain_le_two_of_dyadic_bound
    (pow_pos (norm_pos_iff.mpr (perronResidue_one_ne_zero hz)) 2)
  intro n
  simpa only [perronResidue_dyadic_energy] using hC n

/-- Reflection supplies the other inequality; no inverse KT dynamics is needed. -/
theorem rh_of_dyadic_residue_bounds
    (bounds : ∀ ρ, NontrivialZetaZero ρ → HasDyadicResidueBound ρ) :
    RiemannHypothesis := by
  intro ρ hz ht hp
  have hρ : NontrivialZetaZero ρ := ⟨hz, ht, hp⟩
  have hleft := re_le_half_of_dyadic_residue_bound hρ (bounds ρ hρ)
  have href := nontrivialZero_reflect hρ
  have hright := re_le_half_of_dyadic_residue_bound href (bounds (1 - ρ) href)
  simp only [Complex.sub_re, Complex.one_re] at hright
  linarith

/-- Exact equivalence records the strength of the remaining bound honestly. -/
theorem rh_iff_dyadic_residue_bounds :
    RiemannHypothesis ↔
      ∀ ρ, NontrivialZetaZero ρ → HasDyadicResidueBound ρ := by
  constructor
  · intro h ρ hz
    have hline := h ρ hz.1 hz.2.1 hz.2.2
    have hgain := (double_energy_iff_on_line ρ).mpr hline
    refine ⟨‖perronResidue ρ 1‖ ^ 2, sq_nonneg _, ?_⟩
    intro n
    rw [perronResidue_dyadic_energy, hgain, mul_comm]
  · exact rh_of_dyadic_residue_bounds

/-- Interface for the concrete KT carrier estimates. Arithmetic correspondence
and a uniform readout estimate are explicit proof obligations, not supplied axioms. -/
theorem rh_of_norm_controlled_readouts {State : Type*}
    (energy : State → ℝ) (energy_nonneg : ∀ s, 0 ≤ energy s)
    (history : ℂ → ℕ → State) (readout : ℂ → State → ℂ)
    (growth : ∀ ρ n,
      energy (history ρ n) = (2 : ℝ) ^ n * energy (history ρ 0))
    (arithmetic : ∀ ρ, NontrivialZetaZero ρ → ∀ n,
      readout ρ (history ρ n) = perronResidue ρ ((2 : ℝ) ^ n))
    (control : ∀ ρ, NontrivialZetaZero ρ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
        ‖readout ρ (history ρ n)‖ ^ 2 ≤ C * energy (history ρ n)) :
    RiemannHypothesis := by
  apply rh_of_dyadic_residue_bounds
  intro ρ hz
  obtain ⟨C, hC, hbound⟩ := control ρ hz
  refine ⟨C * energy (history ρ 0),
    mul_nonneg hC (energy_nonneg _), ?_⟩
  intro n
  have hb := hbound n
  rw [arithmetic ρ hz n, growth ρ n] at hb
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hb

end KTLean.Riemann.KTDyadicResidueBridge50

open KTLean.Riemann.KTDyadicResidueBridge50

#print axioms nontrivialZero_reflect
#print axioms perronResidue_one_ne_zero
#print axioms perronResidue_dyadic_energy
#print axioms re_le_half_of_dyadic_residue_bound
#print axioms rh_of_dyadic_residue_bounds
#print axioms rh_iff_dyadic_residue_bounds
#print axioms rh_of_norm_controlled_readouts
