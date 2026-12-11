import KTLean.Riemann.KTPascalArithmeticReadout51
import Mathlib.NumberTheory.Chebyshev

/-!
# Module 52 — Exact Pascal accumulation, dyadic transport, and a growth test

The arithmetic readout from Module 51 has two linked accumulators:
  M(N) = product of the Pascal contents at rows 1 through N;
  S(N) = sum of their logarithmic weights.

We prove M(N) = lcm(1,...,N), S(N) = psi(N), and log M(N) = S(N).
Each successor therefore adds log C(N+1) and multiplies by C(N+1).
Dyadic transport uses every newly encountered row in the block (N,2N].
The centered arithmetic difference E(N) = S(N) - N has an exact block law.
The identified Perron integrand has residue x at its pole s=1, establishing
the classical linear contribution. No full Perron inversion is asserted.

A Chebyshev lower bound proves that the raw positive accumulator cannot
satisfy the squared-amplitude bound C*2^k at cutoffs N=2^k. Thus S is not
itself the controlled individual-zero residue readout required in Module 50.

This file establishes arithmetic accumulation and its actual scale law.
It does not identify an arithmetic doubling with one Euler event, prove a
bound on E, or extract individual zero modes through a bounded projection.
The centered aggregate and an individual Perron residue are distinct objects.
-/

open scoped BigOperators Topology
open Filter

namespace KTLean.Riemann.KTPascalAccumulatorTransport52

open KTPascalArithmeticReadout51

/-- Retain every arithmetic factor revealed by successive Pascal rows. -/
def multiplicativeAccumulator (N : ℕ) : ℕ :=
  ∏ n ∈ Finset.Ioc 0 N, pascalContent n

/-- The logarithmic history paired with the multiplicative accumulator. -/
noncomputable def additiveAccumulator (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, pascalWeight n

/-- Explicit centering of the aggregate sum; no growth bound is asserted. -/
noncomputable def centeredAccumulator (N : ℕ) : ℝ :=
  additiveAccumulator N - N

theorem pascalContent_pos (n : ℕ) : 0 < pascalContent n := by
  rw [pascalContent_eq]
  split_ifs
  · exact Nat.minFac_pos n
  · omega

theorem multiplicativeAccumulator_pos (N : ℕ) :
    0 < multiplicativeAccumulator N :=
  Finset.prod_pos (fun n _ => pascalContent_pos n)

theorem multiplicativeAccumulator_succ (N : ℕ) :
    multiplicativeAccumulator (N + 1) =
      multiplicativeAccumulator N * pascalContent (N + 1) := by
  exact Finset.prod_Ioc_succ_top (Nat.zero_le N) pascalContent

theorem additiveAccumulator_succ (N : ℕ) :
    additiveAccumulator (N + 1) =
      additiveAccumulator N + pascalWeight (N + 1) := by
  exact Finset.sum_Ioc_succ_top (Nat.zero_le N) pascalWeight

theorem additiveAccumulator_eq_psi (N : ℕ) :
    additiveAccumulator N = Chebyshev.psi N := by
  simp only [additiveAccumulator, Chebyshev.psi, Nat.floor_natCast,
    pascalWeight_eq_vonMangoldt]

theorem log_multiplicativeAccumulator (N : ℕ) :
    Real.log (multiplicativeAccumulator N : ℝ) = additiveAccumulator N := by
  unfold multiplicativeAccumulator additiveAccumulator
  rw [Nat.cast_prod, Real.log_prod]
  · rfl
  · intro n hn
    exact_mod_cast (Nat.ne_of_gt (pascalContent_pos n))

theorem multiplicativeAccumulator_eq_lcmUpto (N : ℕ) :
    multiplicativeAccumulator N = Nat.lcmUpto N := by
  have h := (log_multiplicativeAccumulator N).trans
    ((additiveAccumulator_eq_psi N).trans (Chebyshev.psi_eq_log_lcmUpto N))
  have heq := Real.log_injOn_pos
    (show (0 : ℝ) < multiplicativeAccumulator N by
      exact_mod_cast multiplicativeAccumulator_pos N)
    (show (0 : ℝ) < Nat.lcmUpto N by
      exact_mod_cast Nat.lcmUpto_pos N) h
  exact_mod_cast heq

/-- All multiplicative contributions between the two arithmetic cutoffs. -/
def multiplicativeDyadicBlock (N : ℕ) : ℕ :=
  ∏ n ∈ Finset.Ioc N (2 * N), pascalContent n

noncomputable def additiveDyadicBlock (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc N (2 * N), pascalWeight n

theorem multiplicativeAccumulator_double (N : ℕ) :
    multiplicativeAccumulator (2 * N) =
      multiplicativeAccumulator N * multiplicativeDyadicBlock N := by
  exact
    (Finset.prod_Ioc_consecutive pascalContent
      (Nat.zero_le N) (by omega)).symm

theorem additiveAccumulator_double (N : ℕ) :
    additiveAccumulator (2 * N) =
      additiveAccumulator N + additiveDyadicBlock N := by
  exact
    (Finset.sum_Ioc_consecutive pascalWeight
      (Nat.zero_le N) (by omega)).symm

theorem log_multiplicativeDyadicBlock (N : ℕ) :
    Real.log (multiplicativeDyadicBlock N : ℝ) = additiveDyadicBlock N := by
  unfold multiplicativeDyadicBlock additiveDyadicBlock
  rw [Nat.cast_prod, Real.log_prod]
  · rfl
  · intro n hn
    exact_mod_cast (Nat.ne_of_gt (pascalContent_pos n))

theorem centeredAccumulator_double (N : ℕ) :
    centeredAccumulator (2 * N) = centeredAccumulator N +
      (additiveDyadicBlock N - N) := by
  unfold centeredAccumulator
  rw [additiveAccumulator_double, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem centeredAccumulator_succ (N : ℕ) :
    centeredAccumulator (N + 1) = centeredAccumulator N +
      (pascalWeight (N + 1) - 1) := by
  unfold centeredAccumulator
  rw [additiveAccumulator_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- The simple pole of zeta contributes residue +1 to its negative
logarithmic derivative. The proof uses the analytic inverse at the pole. -/
theorem logDeriv_riemannZeta_residue_one :
    Tendsto (fun s : ℂ => (s - 1) * (-logDeriv riemannZeta s))
      (𝓝[≠] 1) (𝓝 1) := by
  let G : ℂ → ℂ :=
    Function.update (fun s => (s - 1) * riemannZeta s) 1 1
  have hG1 : G 1 = 1 := by
    simp [G]
  have hGdiff : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ G s := by
    intro s hs
    apply ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hs] with z hz
    simp [G, Function.update_of_ne hz]
  have hG : AnalyticAt ℂ G 1 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hGdiff s hs
    · simpa only [G, continuousAt_update_same] using riemannZeta_residue_one
  have hGne : G 1 ≠ 0 := by
    simp [hG1]
  let f : ℂ → ℂ := fun s => (s - 1) / G s
  have hf : AnalyticAt ℂ f 1 :=
    (analyticAt_id.sub analyticAt_const).div hG hGne
  have hf0 : f 1 = 0 := by
    simp [f]
  have hfd : HasDerivAt f 1 1 := by
    simpa [f, hG1] using
      ((hasDerivAt_id (1 : ℂ)).sub_const 1).fun_div
        hG.differentiableAt.hasDerivAt hGne
  have hf' : deriv f 1 ≠ 0 := by
    rw [hfd.deriv]
    exact one_ne_zero
  apply (hf.tendsto_mul_logDeriv_simple_zero hf0 hf').congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have heq : f =ᶠ[𝓝 s] (fun z : ℂ => (riemannZeta z)⁻¹) := by
    filter_upwards [eventually_ne_nhds hs] with z hz
    simp only [f, G, Function.update_of_ne hz, div_mul_eq_div_div,
      div_self (sub_ne_zero.mpr hz), one_div]
  have hlog :
      logDeriv f s = logDeriv (fun z : ℂ => (riemannZeta z)⁻¹) s := by
    simp only [logDeriv_apply]
    rw [heq.deriv_eq, heq.eq_of_nhds]
  rw [hlog]
  have hinv := logDeriv_fun_zpow (f := riemannZeta)
    (differentiableAt_riemannZeta hs) (-1 : ℤ)
  simpa only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] using
    congrArg (fun z : ℂ => (s - 1) * z) hinv

/-- The Perron contribution of the pole at one is exactly the arithmetic
scale x, identifying the classical scale used in the centered accumulator. -/
theorem pascalPerron_pole_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℂ => (s - 1) * pascalPerronExtension x s)
      (𝓝[≠] 1) (𝓝 (x : ℂ)) := by
  have hc : ContinuousAt (fun s : ℂ => (x : ℂ)^s / s) 1 :=
    (continuousAt_const_cpow (Complex.ofReal_ne_zero.mpr hx.ne')).div
      continuousAt_id one_ne_zero
  have h := logDeriv_riemannZeta_residue_one.mul
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [pascalPerronExtension, Complex.cpow_one, div_one, one_mul,
    mul_div_assoc, mul_assoc] using h

private theorem index_le_power (j : ℕ) : j + 4 ≤ 2 ^ (j + 2) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    calc
      (j + 1) + 4 ≤ 2 * (j + 4) := by omega
      _ ≤ 2 * 2 ^ (j + 2) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ ((j + 1) + 2) := by
        simpa only [Nat.add_assoc] using
          (pow_succ' (2 : ℕ) (j + 2)).symm

/-- An explicit lower bound at every dyadic scale from 8 onwards. -/
theorem psi_dyadic_lower (j : ℕ) :
    (Real.log 2 / 2) * (2 : ℝ) ^ (j + 3) ≤
      Chebyshev.psi ((2 : ℝ) ^ (j + 3)) := by
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 1 ≤ (2 : ℝ) ^ (j + 3) := one_le_pow₀ (by norm_num)
  have hstep : (2 : ℝ) ^ (j + 3) + 1 ≤ (2 : ℝ) ^ (j + 4) := by
    have hp4 : (2 : ℝ) ^ (j + 4) = (2 : ℝ) ^ (j + 3) * 2 := by
      simpa only [Nat.add_assoc] using
        (pow_succ (2 : ℝ) (j + 3))
    rw [hp4]
    linarith
  have hlog := Real.log_le_log
    (by positivity : 0 < (2 : ℝ) ^ (j + 3) + 1) hstep
  rw [Real.log_pow] at hlog
  have hindex : (j : ℝ) + 4 ≤ (2 : ℝ) ^ (j + 2) := by
    exact_mod_cast index_le_power j
  have hsmall := mul_le_mul_of_nonneg_right hindex hlogpos.le
  have hcheb := Chebyshev.psi_ge (2 ^ (j + 3))
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hcheb
  have hhalf : (2 : ℝ) ^ (j + 3) = 2 * (2 : ℝ) ^ (j + 2) := by
    simpa only [Nat.add_assoc] using
      (pow_succ' (2 : ℝ) (j + 2))
  push_cast at hlog
  rw [hhalf] at hcheb hlog ⊢
  nlinarith only [hlog, hsmall, hcheb]

/-- The raw positive arithmetic accumulator cannot satisfy the squared
readout bound required for individual zero residues in Module 50. -/
theorem no_uniform_dyadic_square_bound :
    ¬ ∃ C : ℝ, ∀ k : ℕ,
      (Chebyshev.psi ((2 : ℝ) ^ k)) ^ 2 ≤ C * (2 : ℝ) ^ k := by
  rintro ⟨C, hC⟩
  let c : ℝ := Real.log 2 / 2
  have hc : 0 < c :=
    div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hbound : ∀ j : ℕ, (2 : ℝ) ^ j ≤ C / c ^ 2 := by
    intro j
    have hy : 0 < (2 : ℝ) ^ (j + 3) :=
      pow_pos (by norm_num) _
    have hlower := psi_dyadic_lower j
    change c * (2 : ℝ) ^ (j + 3) ≤ _ at hlower
    have hsquare := (sq_le_sq₀ (mul_nonneg hc.le hy.le)
      (Chebyshev.psi_nonneg _)).mpr hlower
    have hb : c ^ 2 * (2 : ℝ) ^ (j + 3) ≤ C := by
      apply (mul_le_mul_iff_left₀ hy).mp
      calc
        c ^ 2 * (2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ (j + 3) =
            (c * (2 : ℝ) ^ (j + 3)) ^ 2 := by ring
        _ ≤ (Chebyshev.psi ((2 : ℝ) ^ (j + 3))) ^ 2 := hsquare
        _ ≤ C * (2 : ℝ) ^ (j + 3) := hC (j + 3)
    calc
      (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 3) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ C / c ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hc)).mpr
          (by nlinarith only [hb])
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C / c ^ 2)
    (by norm_num : (1 : ℝ) < 2)
  exact (not_lt_of_ge (hbound j)) hj

/-- The obstruction applies to the exact Pascal accumulator, with the
same dyadic arithmetic cutoff used for the residue criterion. -/
theorem additiveAccumulator_no_uniform_dyadic_bound :
    ¬ ∃ C : ℝ, ∀ k : ℕ,
      (additiveAccumulator (2 ^ k)) ^ 2 ≤ C * (2 : ℝ) ^ k := by
  rintro ⟨C, hC⟩
  apply no_uniform_dyadic_square_bound
  refine ⟨C, ?_⟩
  intro k
  simpa only [additiveAccumulator_eq_psi, Nat.cast_pow, Nat.cast_ofNat]
    using hC k

end KTLean.Riemann.KTPascalAccumulatorTransport52

open KTLean.Riemann.KTPascalAccumulatorTransport52

#print axioms multiplicativeAccumulator_pos
#print axioms multiplicativeAccumulator_succ
#print axioms additiveAccumulator_succ
#print axioms additiveAccumulator_eq_psi
#print axioms log_multiplicativeAccumulator
#print axioms multiplicativeAccumulator_eq_lcmUpto
#print axioms multiplicativeAccumulator_double
#print axioms additiveAccumulator_double
#print axioms log_multiplicativeDyadicBlock
#print axioms centeredAccumulator_double
#print axioms centeredAccumulator_succ
#print axioms logDeriv_riemannZeta_residue_one
#print axioms pascalPerron_pole_one
#print axioms psi_dyadic_lower
#print axioms no_uniform_dyadic_square_bound
#print axioms additiveAccumulator_no_uniform_dyadic_bound
