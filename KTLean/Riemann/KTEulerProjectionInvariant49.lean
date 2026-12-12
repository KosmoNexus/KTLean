import KTLean.BraidedQuaternion
import KTLean.Fano
import KTLean.Riemann.QuaternionicHopfProjection

/-!
# Module 49 — Euler compute, quadratic scale, and projection escrow

The proposed compute event is `X ↦ X + X ⋆ U`, using the existing
Pascal-routed Cayley–Dickson product. Its multiplication is evaluated
before addition; successive events are ordered, without reassociation.

For every pure unit direction U in the eight-real-coordinate carrier,
the event doubles total squared norm. We exhibit all seven coordinate
directions in an incidence-preserving labeling of the existing Fano plane.
Any finite history of these directions therefore has exact gain 2^n,
and cannot absorb a nonzero state.

Projection retains this scale law but can reveal a previously hidden
phase. Actual Cayley–Dickson right multiplication by (q,0) sends (a,b)
to (a*q,b*star q). This differs from the common right Hopf gauge action
(a*q,b*q). We compute that distinction and give an explicit witness.

The update, choice of history, and labeling are explicit data. We do not
derive a canonical Tkairos/Yang–Baxter history or an arithmetic dilation
from them. Full-state norm scaling is not a theorem about each complex
readout, zeta zeros, or RH.
-/

namespace KTLean.Riemann.KTEulerProjectionInvariant49

open scoped Quaternion
open CayleyDicksonQuaternion

/-- One additive event with its obligate routed multiplication. -/
noncomputable def eulerStep (u x : QuaternionicPair) : QuaternionicPair :=
  x + BraidedQuaternion.pascalRoutedMul x u

theorem eulerStep_eq_cd (u x : QuaternionicPair) :
    eulerStep u x = x + cdMul x u := by
  rw [eulerStep, BraidedQuaternion.pascalRoutedMul_eq_cdMul]

/-- Exact quadratic gain, before restricting the direction. -/
theorem euler_energy (u x : QuaternionicPair) :
    quaternionicTotalNorm (eulerStep u x) =
      quaternionicTotalNorm x *
        (1 + 2 * u.1.re + quaternionicTotalNorm u) := by
  rw [eulerStep_eq_cd]
  simp only [quaternionicTotalNorm, cdMul, Prod.fst_add, Prod.snd_add,
    Quaternion.normSq_def', Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- Doubling holds on the entire sphere of pure unit directions. -/
theorem euler_energy_doubles (u x : QuaternionicPair)
    (hpure : u.1.re = 0) (hunit : quaternionicTotalNorm u = 1) :
    quaternionicTotalNorm (eulerStep u x) = 2 * quaternionicTotalNorm x := by
  rw [euler_energy, hpure, hunit]
  ring

theorem totalNorm_real_smul (r : ℝ) (x : QuaternionicPair) :
    quaternionicTotalNorm (r • x) = r ^ 2 * quaternionicTotalNorm x := by
  change Quaternion.normSq (r • x.1) + Quaternion.normSq (r • x.2) =
    r ^ 2 * (Quaternion.normSq x.1 + Quaternion.normSq x.2)
  rw [Quaternion.normSq_smul, Quaternion.normSq_smul]
  ring

/-- Separate the forced gain of this update from its direction change. -/
noncomputable def normalizedEulerStep (u x : QuaternionicPair) : QuaternionicPair :=
  (Real.sqrt 2)⁻¹ • eulerStep u x

theorem normalizedEulerStep_energy (u x : QuaternionicPair)
    (hpure : u.1.re = 0) (hunit : quaternionicTotalNorm u = 1) :
    quaternionicTotalNorm (normalizedEulerStep u x) = quaternionicTotalNorm x := by
  rw [normalizedEulerStep, totalNorm_real_smul, euler_energy_doubles u x hpure hunit,
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The normalized event acts on the existing Hopf input carrier S7. -/
noncomputable def normalizedEulerS7 (u : QuaternionicPair)
    (hpure : u.1.re = 0) (hunit : quaternionicTotalNorm u = 1)
    (x : QuaternionicS7) : QuaternionicS7 :=
  ⟨normalizedEulerStep u x.1, by
    rw [normalizedEulerStep_energy u x.1 hpure hunit]
    exact x.2⟩

/-- The standard quaternion coordinate representatives, written directly so
    the Euler/Hopf estimates do not import the unrelated arithmetic Q8 chain. -/
def qi : HQ := ⟨0, 1, 0, 0⟩
def qj : HQ := ⟨0, 0, 1, 0⟩
def qk : HQ := ⟨0, 0, 0, 1⟩

private theorem qi_coords : qi = (⟨0, 1, 0, 0⟩ : HQ) := rfl
private theorem qj_coords : qj = (⟨0, 0, 1, 0⟩ : HQ) := rfl
private theorem qk_coords : qk = (⟨0, 0, 0, 1⟩ : HQ) := rfl

/-- A labeled realization, not a uniqueness claim. The order makes
the unsigned products agree with the repository's cyclic Fano table. -/
def fanoAxis : Fano.Point → QuaternionicPair :=
  ![e0 qi, e0 qj, e1 1, e0 qk, e1 qj, e1 qk, e1 qi]

theorem fanoAxis_pure_unit (p : Fano.Point) :
    (fanoAxis p).1.re = 0 ∧ quaternionicTotalNorm (fanoAxis p) = 1 := by
  fin_cases p <;>
    norm_num [fanoAxis, e0, e1, qi_coords, qj_coords, qk_coords,
      quaternionicTotalNorm, Quaternion.normSq_def']

/-- One norm-preserving S7 event for each Fano address. -/
noncomputable def normalizedFanoStep (p : Fano.Point) : QuaternionicS7 → QuaternionicS7 :=
  normalizedEulerS7 (fanoAxis p) (fanoAxis_pure_unit p).1 (fanoAxis_pure_unit p).2

/-- Distinct Fano addresses multiply to the completing address up to sign.
The full product retains the sign; the incidence statement forgets it. -/
theorem fanoAxis_incidence (p q : Fano.Point) (hne : p ≠ q) :
    cdMul (fanoAxis p) (fanoAxis q) = fanoAxis (Fano.complete p q) ∨
      cdMul (fanoAxis p) (fanoAxis q) = -fanoAxis (Fano.complete p q) := by
  fin_cases p <;> fin_cases q
  all_goals first | exact (hne rfl).elim | skip
  all_goals
    simp only [Fano.complete, Fano.completionTable]
    norm_num [Matrix.cons_val]
    simp only [fanoAxis, Matrix.cons_val]
    norm_num [e0, e1, cdMul,
      qi_coords, qj_coords, qk_coords, Prod.ext_iff, Quaternion.ext_iff,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem fano_step_energy (p : Fano.Point) (x : QuaternionicPair) :
    quaternionicTotalNorm (eulerStep (fanoAxis p) x) =
      2 * quaternionicTotalNorm x :=
  euler_energy_doubles _ _ (fanoAxis_pure_unit p).1 (fanoAxis_pure_unit p).2

/-- Execute the supplied history in order, retaining the full pair at each transition. -/
noncomputable def runHistory : List Fano.Point → QuaternionicPair → QuaternionicPair
  | [], x => x
  | p :: ps, x => runHistory ps (eulerStep (fanoAxis p) x)

theorem history_energy (ps : List Fano.Point) (x : QuaternionicPair) :
    quaternionicTotalNorm (runHistory ps x) =
      (2 : ℝ) ^ ps.length * quaternionicTotalNorm x := by
  induction ps generalizing x with
  | nil => simp [runHistory]
  | cons p ps ih =>
    rw [runHistory, ih, fano_step_energy, List.length_cons, pow_succ]
    ring

/-- The scale-compensated quadratic quantity is constant along histories. -/
theorem history_compensated_energy (ps : List Fano.Point) (x : QuaternionicPair) :
    quaternionicTotalNorm (runHistory ps x) / (2 : ℝ) ^ ps.length =
      quaternionicTotalNorm x := by
  rw [history_energy]
  field_simp

theorem totalNorm_eq_zero_iff (x : QuaternionicPair) :
    quaternionicTotalNorm x = 0 ↔ x = 0 := by
  rw [quaternionicTotalNorm,
    add_eq_zero_iff_of_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg,
    Quaternion.normSq_eq_zero, Quaternion.normSq_eq_zero]
  constructor
  · rintro ⟨ha, hb⟩
    exact Prod.ext ha hb
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Nonabsorption means a nonzero full state cannot become zero. -/
theorem history_nonabsorbing (ps : List Fano.Point) (x : QuaternionicPair)
    (hx : x ≠ 0) : runHistory ps x ≠ 0 := by
  intro h
  have he := history_energy ps x
  have hz : quaternionicTotalNorm (runHistory ps x) = 0 :=
    (totalNorm_eq_zero_iff _).2 h
  rw [hz] at he
  have hn : quaternionicTotalNorm x = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (by norm_num))
  exact hx ((totalNorm_eq_zero_iff _).1 hn)

/-- The Hopf output is quadratic: its squared radius gains 4^n. -/
theorem history_hopf_radius (ps : List Fano.Point) (x : QuaternionicPair) :
    quaternionicHopfRadiusSq (runHistory ps x) =
      (4 : ℝ) ^ ps.length * quaternionicHopfRadiusSq x := by
  rw [quaternionic_hopf_radius_identity, history_energy,
    quaternionic_hopf_radius_identity, mul_pow, ← pow_mul, mul_comm ps.length 2,
    pow_mul]
  norm_num

/-- Actual first-block right multiplication has conjugate second-block phase. -/
theorem euler_first_block (u : HQ) (x : QuaternionicPair) :
    eulerStep (e0 u) x =
      (x.1 * (1 + u), x.2 * (1 + star u)) := by
  rcases x with ⟨a, b⟩
  rw [eulerStep_eq_cd]
  simp [cdMul, e0, mul_add]

/-- A pure quaternion conjugates to its negative. -/
theorem star_eq_neg_of_re_zero (u : HQ) (hu : u.re = 0) : star u = -u := by
  apply Quaternion.ext <;> simp [hu]

/-- A pure unit quaternion squares to minus one. -/
theorem pure_unit_square (u : HQ) (hre : u.re = 0)
    (hnorm : Quaternion.normSq u = 1) : u * u = -1 := by
  calc
    u * u = -(u * star u) := by rw [star_eq_neg_of_re_zero u hre, mul_neg u u, neg_neg]
    _ = -1 := by rw [Quaternion.self_mul_star, hnorm]; norm_num

/-- Exact visible vector after a first-block Euler step. -/
theorem first_block_hopf_vector (u : HQ) (hre : u.re = 0)
    (hnorm : Quaternion.normSq u = 1) (x : QuaternionicPair) :
    quaternionicHopfVector (eulerStep (e0 u) x) =
      (4 : HQ) * (x.1 * u * star x.2) := by
  rw [euler_first_block]
  change (2 : HQ) * ((x.1 * (1 + u)) * star (x.2 * (1 + star u))) = _
  rw [star_mul, star_add (1 : HQ) (star u), star_one, star_star]
  have hs : (1 + u) * (1 + u) = 2 * u := by
    noncomm_ring [pure_unit_square u hre hnorm]
  calc
    _ = (2 : HQ) * (x.1 * ((1 + u) * (1 + u)) * star x.2) := by
      simp only [mul_assoc]
    _ = _ := by rw [hs]; noncomm_ring

/-- For first-block axes the scalar coordinate has the same gain as N.
This statement is restricted to the first quaternionic block. -/
theorem first_block_hopf_scalar (u : HQ) (hre : u.re = 0)
    (hnorm : Quaternion.normSq u = 1) (x : QuaternionicPair) :
    quaternionicHopfScalar (eulerStep (e0 u) x) =
      2 * quaternionicHopfScalar x := by
  have hplus : Quaternion.normSq (1 + u) = 2 := by
    rw [Quaternion.normSq_add, hnorm]
    norm_num [hre]
  have hstar : Quaternion.normSq (1 + star u) = 2 := by
    rw [Quaternion.normSq_add, Quaternion.normSq_star, hnorm]
    norm_num [hre]
  rw [euler_first_block]
  simp only [quaternionicHopfScalar, Quaternion.normSq.map_mul, hplus, hstar]
  ring

/-- Before the event, a common right phase is invisible. After the event,
it conjugates the active direction inside the visible coordinate. -/
theorem escrow_enters_visible_transport (u : HQ) (hre : u.re = 0)
    (hnorm : Quaternion.normSq u = 1) (h : UnitQuaternion) (x : QuaternionicPair) :
    quaternionicHopfVector
        (eulerStep (e0 u) (quaternionicRightMultiply h x)) =
      (4 : HQ) * (x.1 * (h.1 * u * star h.1) * star x.2) := by
  rw [first_block_hopf_vector u hre hnorm]
  simp only [quaternionicRightMultiply, star_mul, mul_assoc]

/-- The standard unit-j gauge element. -/
def unitJ : UnitQuaternion :=
  ⟨qj, by norm_num [qj, Quaternion.normSq_def']⟩

/-- The two raw lifts are related by the unit-j gauge action. -/
def liftA : QuaternionicPair := (1, 1)
def liftB : QuaternionicPair := (qj, qj)

theorem lifts_are_gauge_related :
    liftB = quaternionicRightMultiply unitJ liftA := by
  simp [liftA, liftB, quaternionicRightMultiply, unitJ]

/-- Full polynomial Hopf observation; its radius is retained. -/
noncomputable def hopfObservation (x : QuaternionicPair) : HQ × ℝ :=
  (quaternionicHopfVector x, quaternionicHopfScalar x)

theorem same_initial_observation : hopfObservation liftA = hopfObservation liftB := by
  rw [lifts_are_gauge_related]
  exact Prod.ext (quaternionic_vector_right_invariant _ _).symm
    (quaternionic_scalar_right_invariant _ _).symm

/-- Equal input observations depart in opposite vector directions. -/
theorem opposite_departures :
    hopfObservation (eulerStep (e0 qi) liftA) = ((4 : HQ) * qi, 0) ∧
    hopfObservation (eulerStep (e0 qi) liftB) = (-(4 : HQ) * qi, 0) := by
  have hr : qi.re = 0 := rfl
  have hn : Quaternion.normSq qi = 1 := by
    norm_num [qi, Quaternion.normSq_def']
  constructor <;> apply Prod.ext
  all_goals
    simp only [hopfObservation, first_block_hopf_vector qi hr hn,
      first_block_hopf_scalar qi hr hn]
    norm_num [liftA, liftB, quaternionicHopfScalar, qi_coords, qj_coords,
      Quaternion.normSq_def', Quaternion.ext_iff, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- Hopf observation alone is insufficient for this fixed-axis event;
retaining a full lift supplies the missing information. -/
theorem no_observation_only_update :
    ¬ ∃ F : (HQ × ℝ) → HQ × ℝ,
      ∀ x, F (hopfObservation x) = hopfObservation (eulerStep (e0 qi) x) := by
  rintro ⟨F, hF⟩
  have he : hopfObservation (eulerStep (e0 qi) liftA) =
      hopfObservation (eulerStep (e0 qi) liftB) := by
    rw [← hF liftA, same_initial_observation, hF liftB]
  rw [opposite_departures.1, opposite_departures.2] at he
  have hi := congrArg (fun z : HQ × ℝ => z.1.imI) he
  norm_num [qi_coords, Quaternion.imI_mul] at hi
  change (4 : ℝ) = -4 at hi
  norm_num at hi

end KTLean.Riemann.KTEulerProjectionInvariant49

open KTLean.Riemann.KTEulerProjectionInvariant49

#print axioms euler_energy
#print axioms euler_energy_doubles
#print axioms normalizedEulerStep_energy
#print axioms normalizedFanoStep
#print axioms fanoAxis_incidence
#print axioms history_energy
#print axioms history_compensated_energy
#print axioms history_nonabsorbing
#print axioms history_hopf_radius
#print axioms first_block_hopf_vector
#print axioms first_block_hopf_scalar
#print axioms escrow_enters_visible_transport
#print axioms same_initial_observation
#print axioms opposite_departures
#print axioms no_observation_only_update
