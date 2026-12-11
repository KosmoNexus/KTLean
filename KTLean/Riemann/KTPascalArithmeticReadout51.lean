import KTLean.PascalForcingCapstone
import KTLean.Riemann.KTResidueScaling43
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic

/-!
# Module 51 — Pascal arithmetic content and the actual zeta residue source

Take the greatest common divisor of the interior integer coefficients of
Pascal row n. The definition contains no primality test. We prove that it
is p when n is a positive power of the prime p, and 1 otherwise. Rows 0
and 1 receive content 1, hence logarithmic weight 0.

The logarithm of this arithmetic content is exactly von Mangoldt's
function. Its Dirichlet series therefore equals the actual -zeta'/zeta
for Re(s) > 1. The classical continuation of the corresponding Perron
integrand has precisely the residues already proved in Module 43.

The ternary adapter connects the construction to every field satisfying
the existing Pascal forcing specification: three divides the interior
content exactly when the entire interior control row is inactive.

This is an explicit readout of full integer Pascal counts, reconstructed
from their retained natural-number addresses. A local trit alone does
not retain these counts. Selecting the interior coefficient ideal and
its logarithm is a mathematical construction; no claim that the seven
axioms uniquely select this observable is made. Including the boundary
coefficients 1 would trivialize the gcd. No norm bound for these analytic
residues, and no RH conclusion, is assumed or proved here.
-/

open scoped BigOperators Topology
open Filter

namespace KTLean.Riemann.KTPascalArithmeticReadout51

/-- Arithmetic content of the interior row; boundary coefficients are excluded. -/
def interiorGCD (n : ℕ) : ℕ :=
  (Finset.Ioo 0 n).gcd (Nat.choose n)

/-- Empty interior rows have content one and logarithmic weight zero. -/
def pascalContent (n : ℕ) : ℕ :=
  if n < 2 then 1 else interiorGCD n

theorem prime_dvd_all_choose_iff {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    (∀ k, 0 < k → k < n → p ∣ n.choose k) ↔
      ∃ r : ℕ, 0 < r ∧ n = p ^ r := by
  constructor
  · intro hall
    letI : Fact p.Prime := ⟨hp⟩
    have hn0 : n ≠ 0 := by omega
    have hpos : 0 < ordCompl[p] n := Nat.ordCompl_pos p hn0
    have hprod := Nat.ordProj_mul_ordCompl_eq_self n p
    have hpowpos : 0 < p ^ n.factorization p := pow_pos hp.pos _
    have hcompl : ordCompl[p] n = 1 := by
      by_contra hne
      have hgt : 1 < ordCompl[p] n := by omega
      have hk : p ^ n.factorization p < n := by nlinarith
      have hdiv := hall (p ^ n.factorization p) hpowpos hk
      have hcongr := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
        (p := p) (k := n.factorization p) (a := ordCompl[p] n) (b := 1)
      simp only [Nat.mul_one, Nat.choose_one_right] at hcongr
      rw [hprod] at hcongr
      exact Nat.not_dvd_ordCompl hp hn0 ((hcongr.dvd_iff (dvd_refl p)).mp hdiv)
    have heq : n = p ^ n.factorization p := by
      simpa only [hcompl, Nat.mul_one] using hprod.symm
    refine ⟨n.factorization p, ?_, ?_⟩
    · by_contra h
      have hv : n.factorization p = 0 := by omega
      rw [hv, pow_zero] at heq
      omega
    · exact heq
  · rintro ⟨r, hr, rfl⟩ k hk hkn
    exact hp.dvd_choose_pow (by omega) (by omega)

theorem interiorGCD_dvd_row {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    interiorGCD n ∣ n.choose k :=
  Finset.gcd_dvd (f := Nat.choose n) (by simpa using And.intro hk hkn)

theorem interiorGCD_dvd_index {n : ℕ} (hn : 2 ≤ n) : interiorGCD n ∣ n := by
  simpa using interiorGCD_dvd_row (n := n) (k := 1) (by omega) (by omega)

theorem prime_dvd_interiorGCD_iff {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    p ∣ interiorGCD n ↔ ∃ r : ℕ, 0 < r ∧ n = p ^ r := by
  rw [interiorGCD, Finset.dvd_gcd_iff]
  simpa only [Finset.mem_Ioo, and_imp] using prime_dvd_all_choose_iff hp hn

theorem interiorGCD_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    interiorGCD (p ^ r) = p := by
  have hn : 2 ≤ p ^ r := (hp.two_le.trans (Nat.le_self_pow (by omega) p))
  obtain ⟨j, hjr, hd⟩ := (Nat.dvd_prime_pow hp).mp (interiorGCD_dvd_index hn)
  have hpdiv : p ∣ interiorGCD (p ^ r) :=
    (prime_dvd_interiorGCD_iff hp hn).mpr ⟨r, hr, rfl⟩
  have hj : 0 < j := by
    by_contra h
    have hj0 : j = 0 := by omega
    rw [hd, hj0, pow_zero] at hpdiv
    exact hp.not_dvd_one hpdiv
  have hk0 : 0 < p ^ (r - 1) := pow_pos hp.pos _
  have hkr : p ^ (r - 1) < p ^ r :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
  have hrow := interiorGCD_dvd_row hk0 hkr
  rw [hd] at hrow
  have hvaluation : ((p ^ r).choose (p ^ (r - 1))).factorization p = 1 := by
    rw [Nat.factorization_choose_prime_pow hp hkr.le (by omega),
      Nat.factorization_pow_self hp]
    omega
  have hle : j ≤ 1 := by
    have := (hp.pow_dvd_iff_le_factorization
      (Nat.ne_of_gt (Nat.choose_pos hkr.le))).mp hrow
    simpa only [hvaluation] using this
  have hj1 : j = 1 := by omega
  simpa only [hj1, pow_one] using hd

theorem interiorGCD_not_prime_pow {n : ℕ} (hn : 2 ≤ n) (hnot : ¬ IsPrimePow n) :
    interiorGCD n = 1 := by
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p hp hdiv
  obtain ⟨r, hr, heq⟩ := (prime_dvd_interiorGCD_iff hp hn).mp hdiv
  exact hnot ((isPrimePow_nat_iff n).mpr ⟨p, r, hp, hr, heq.symm⟩)

theorem pascalContent_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    pascalContent (p ^ r) = p := by
  have hn : 2 ≤ p ^ r := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  rw [pascalContent, if_neg (by omega)]
  exact interiorGCD_prime_pow hp hr

theorem pascalContent_not_prime_pow {n : ℕ} (hn : ¬ IsPrimePow n) :
    pascalContent n = 1 := by
  unfold pascalContent
  split_ifs with h
  · rfl
  · exact interiorGCD_not_prime_pow (by omega) hn

theorem pascalContent_eq (n : ℕ) :
    pascalContent n = if IsPrimePow n then n.minFac else 1 := by
  split_ifs with h
  · obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff n).mp h
    rw [pascalContent_prime_pow hp hr, Nat.pow_minFac (by omega), hp.minFac_eq]
  · exact pascalContent_not_prime_pow h

theorem pascalContent_log_eq_vonMangoldt (n : ℕ) :
    Real.log (pascalContent n : ℝ) = ArithmeticFunction.vonMangoldt n := by
  rw [pascalContent_eq, ArithmeticFunction.vonMangoldt_apply]
  split_ifs <;> simp

/-- The existing ternary interior row is inactive exactly when three
divides the common arithmetic factor of its full binomial coefficients. -/
theorem three_dvd_interiorGCD_iff (n : ℕ) :
    3 ∣ interiorGCD n ↔
      ∀ k ∈ Finset.Ioo 0 n, PascalMod3.control n k = .inactive := by
  simp only [interiorGCD, Finset.dvd_gcd_iff,
    PascalMod3.control_eq_inactive_iff, PascalMod3.residue,
    Nat.dvd_iff_mod_eq_zero]

/-- The adapter applies to every field satisfying the existing forced
single-seed, two-parent triadic propagation specification. -/
theorem three_dvd_interiorGCD_iff_admissible
    (field : ℕ → ℕ → PascalMod3.Control)
    (hfield : PascalForcingPropagationUniqueness.SatisfiesPropagation field)
    (n : ℕ) :
    3 ∣ interiorGCD n ↔
      ∀ k ∈ Finset.Ioo 0 n, field n k = .inactive := by
  rw [PascalForcingCapstone.any_admissible_field_eq_pascal field hfield]
  exact three_dvd_interiorGCD_iff n

/-- For nonempty interiors, an all-inactive ternary row occurs exactly at
positive powers of three. This uses the existing Pascal control field. -/
theorem inactive_interior_iff_power_three {n : ℕ} (hn : 2 ≤ n) :
    (∀ k ∈ Finset.Ioo 0 n, PascalMod3.control n k = .inactive) ↔
      ∃ r : ℕ, 0 < r ∧ n = 3 ^ r := by
  rw [← three_dvd_interiorGCD_iff]
  exact prime_dvd_interiorGCD_iff Nat.prime_three hn

/-- The raw integer count whose reduction gives the existing ternary control. -/
theorem control_is_integer_count_reduction (n k : ℕ) :
    PascalMod3.control n k = PascalMod3.controlOfNat (Nat.choose n k) := rfl

/-- Readout defined directly from integer Pascal content, without prime labels. -/
noncomputable def pascalWeight (n : ℕ) : ℝ :=
  Real.log (pascalContent n : ℝ)

theorem pascalWeight_eq_vonMangoldt (n : ℕ) :
    pascalWeight n = ArithmeticFunction.vonMangoldt n :=
  pascalContent_log_eq_vonMangoldt n

/-- Exact additive closure over divisors: the primitive weights recover log n. -/
theorem pascalWeight_divisor_sum (n : ℕ) :
    ∑ d ∈ n.divisors, pascalWeight d = Real.log n := by
  simp_rw [pascalWeight_eq_vonMangoldt]
  exact ArithmeticFunction.vonMangoldt_sum

/-- The series is only asserted to converge on the right half-plane below. -/
noncomputable def pascalDirichlet (s : ℂ) : ℂ :=
  LSeries (fun n => (pascalWeight n : ℂ)) s

theorem pascalDirichlet_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (pascalWeight n : ℂ)) s := by
  simpa only [pascalWeight_eq_vonMangoldt] using
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs

/-- Identification with the actual zeta logarithmic derivative, on the
proved convergence domain. This is not an identity of divergent sums. -/
theorem pascalDirichlet_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    pascalDirichlet s = -logDeriv riemannZeta s := by
  unfold pascalDirichlet
  simp_rw [pascalWeight_eq_vonMangoldt]
  simpa only [logDeriv_apply, neg_div] using
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

/-- The classical expression extending the Pascal Perron integrand.
Its agreement with the convergent Pascal series is proved next. -/
noncomputable def pascalPerronExtension (x : ℝ) (s : ℂ) : ℂ :=
  -logDeriv riemannZeta s * (x : ℂ) ^ s / s

theorem pascalPerronExtension_agrees {s : ℂ} (hs : 1 < s.re) (x : ℝ) :
    pascalDirichlet s * (x : ℂ) ^ s / s = pascalPerronExtension x s := by
  rw [pascalDirichlet_eq_neg_logDeriv hs]
  rfl

/-- The continuation of the identified Pascal integrand has the exact
multiplicity-sensitive Perron residue from Module 43. -/
theorem pascalPerron_residue {ρ : ℂ}
    (hz : KTResidueScaling43.NontrivialZetaZero ρ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℂ => (s - ρ) * pascalPerronExtension x s)
      (𝓝[≠] ρ) (𝓝 (KTResidueScaling43.perronResidue ρ x)) := by
  exact KTResidueScaling43.zeta_perron_residue hz.2.2 hz.1 hx

end KTLean.Riemann.KTPascalArithmeticReadout51

open KTLean.Riemann.KTPascalArithmeticReadout51

#print axioms prime_dvd_all_choose_iff
#print axioms interiorGCD_prime_pow
#print axioms interiorGCD_not_prime_pow
#print axioms pascalContent_eq
#print axioms pascalContent_log_eq_vonMangoldt
#print axioms three_dvd_interiorGCD_iff_admissible
#print axioms inactive_interior_iff_power_three
#print axioms pascalWeight_divisor_sum
#print axioms pascalDirichlet_summable
#print axioms pascalDirichlet_eq_neg_logDeriv
#print axioms pascalPerronExtension_agrees
#print axioms pascalPerron_residue
