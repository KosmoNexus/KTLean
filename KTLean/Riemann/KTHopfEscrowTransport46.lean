import KTLean.Riemann.QuaternionicHopfEscrow
import KTLean.Riemann.KTWovenReturn45

/-!
# Module 46 — Hopf escrow under exchange and at a woven return

Apply the existing Yang–Baxter crossing to the two quaternion blocks. Compute
its visible Hopf action and its transport of the anchored escrow coordinate.
Test an autonomous lift of the woven observations from Module 45 against
their two different departures. Finally, determine which raw quadratic norms
are compatible with a given normalized endpoint.
-/

namespace KTLean.Riemann.KTHopfEscrowTransport46

/-- The existing block crossing preserves the unit sphere. -/
def crossLift (x : QuaternionicS7) : QuaternionicS7 :=
  ⟨YangBaxterRouting.crossing x.1, by
    change Quaternion.normSq x.1.2 + Quaternion.normSq x.1.1 = 1
    rw [add_comm]
    exact x.2⟩

/-- The crossing conjugates the visible quaternion and negates the visible scalar. -/
theorem crossing_hopf (x : QuaternionicS7) :
    (quaternionicHopf (crossLift x)).1 =
      (star (quaternionicHopf x).1.1, -(quaternionicHopf x).1.2) := by
  apply Prod.ext
  · change (2 : HQ) * (x.1.2 * star x.1.1) = star ((2 : HQ) * (x.1.1 * star x.1.2))
    rw [two_mul, two_mul, star_add (x.1.1 * star x.1.2) (x.1.1 * star x.1.2),
      star_mul_star x.1.1 x.1.2]
  · change Quaternion.normSq x.1.2 - Quaternion.normSq x.1.1 =
      -(Quaternion.normSq x.1.1 - Quaternion.normSq x.1.2)
    exact (neg_sub _ _).symm

theorem crossing_right_phase (x : QuaternionicS7) (u : UnitQuaternion) :
    crossLift (quaternionicRightMultiplyS7 u x) =
      quaternionicRightMultiplyS7 u (crossLift x) := rfl

/-- Transport both the complete state and its reference by the same crossing. -/
def crossFiber (x : QuaternionicS7) (y : QuaternionicHopfFiber x) :
    QuaternionicHopfFiber (crossLift x) :=
  ⟨crossLift y.1, by
    apply Subtype.ext
    rw [crossing_hopf, crossing_hopf, y.2]⟩

theorem crossing_transports_escrow (x : QuaternionicS7) (y : QuaternionicHopfFiber x) :
    escrowOfFiber (crossLift x) (crossFiber x y) = escrowOfFiber x y := by
  symm
  apply anchored_escrow_unique
  apply Subtype.ext
  have hy := congrArg Subtype.val (fiberFromEscrow_escrowOfFiber x y)
  change quaternionicRightMultiplyS7 (escrowOfFiber x y) (crossLift x) = crossLift y.1
  rw [← crossing_right_phase]
  exact congrArg crossLift hy

/-- Repeating a block exchange precludes a nonzero readout that doubles on every exchange. -/
theorem exchange_doubling_forces_zero (energy : QuaternionicS7 → ℝ)
    (doubles : ∀ x, energy (crossLift x) = 2 * energy x) (x : QuaternionicS7) :
    energy x = 0 := by
  have twice := doubles (crossLift x)
  change energy x = 2 * energy (crossLift x) at twice
  linarith [doubles x]

open YangBaxterForcingIntertwinedOperation KTWovenReturn45

/-- Test the choice of one block crossing per Pascal row advance. At the next
first return, a seven-step interval exchanges the blocks and a 56-step
interval restores the entire lift. The address dynamics fixes the interval. -/
theorem exchange_at_next_woven_return (n : ℕ) (closed : Closes n) (x : QuaternionicS7) :
    let gap := if PascalMod3.control n 1 = .positive then 7 else 56
    FirstReturn n gap ∧
      crossLift^[gap] x = if PascalMod3.control n 1 = .positive then crossLift x else x := by
  dsimp only
  refine ⟨next_return_from_row n closed, ?_⟩
  have invol : Function.Involutive crossLift := fun _ => rfl
  split
  · exact congrFun (invol.iterate_two_mul_add_one 3) x
  · exact congrFun (invol.iterate_two_mul 28) x

/-- Suppose a single autonomous update realizes the woven walk, its triadic
control can be read from the Hopf projection, and the two closures coincide
as full Hopf observations. Then a unique relative phase relates the lifts,
and the update makes that hidden distinction visible on the next step.
Equality as Hopf observations is an explicit modeling hypothesis. -/
theorem woven_departures_detect_escrow
    (lift : ℕ → QuaternionicS7) (step : QuaternionicS7 → QuaternionicS7)
    (readControl : QuaternionicS4 → PascalMod3.Control)
    (advance : ∀ n, step (lift n) = lift (n + 1))
    (reads : ∀ n, readControl (quaternionicHopf (lift n)) = (interactionValue (pairAt n)).2)
    (same : quaternionicHopf (lift 7) = quaternionicHopf (lift 14)) :
    ∃! u : UnitQuaternion,
      quaternionicRightMultiplyS7 u (lift 7) = lift 14 ∧
      quaternionicHopf (step (quaternionicRightMultiplyS7 u (lift 7))) ≠
        quaternionicHopf (step (lift 7)) := by
  obtain ⟨u, hu, unique⟩ := quaternionic_unique_phase_between _ _ same
  refine ⟨u, ⟨hu, ?_⟩, fun v hv => unique v hv.1⟩
  rw [hu, advance, advance]
  intro heq
  have h := congrArg readControl heq
  rw [reads, reads] at h
  obtain ⟨_, hneg, hpos⟩ := different_departures
  change (interactionValue (pairAt 15)).2 = (interactionValue (pairAt 8)).2 at h
  rw [hpos, hneg] at h
  contradiction

/-- Every positive raw squared norm occurs above the very same normalized
complete endpoint. Normalization here is division by the actual raw norm.
For a unit input, the parameter is also the one-step squared-norm gain. -/
theorem normalized_endpoint_allows_any_gain (y : QuaternionicS7) {gain : ℝ}
    (hg : 0 < gain) :
    ∃ raw : QuaternionicPair, quaternionicTotalNorm raw = gain ∧
      (Real.sqrt (quaternionicTotalNorm raw))⁻¹ • raw = y.1 := by
  refine ⟨Real.sqrt gain • y.1, ?_⟩
  have hn : quaternionicTotalNorm (Real.sqrt gain • y.1) = gain := by
    change Quaternion.normSq (Real.sqrt gain • y.1.1) +
      Quaternion.normSq (Real.sqrt gain • y.1.2) = gain
    rw [Quaternion.normSq_smul, Quaternion.normSq_smul, ← mul_add,
      Real.sq_sqrt hg.le, show Quaternion.normSq y.1.1 + Quaternion.normSq y.1.2 = 1 from y.2,
      mul_one]
  refine ⟨hn, ?_⟩
  rw [hn, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hg).ne', one_smul]

end KTLean.Riemann.KTHopfEscrowTransport46

open KTLean.Riemann.KTHopfEscrowTransport46

#print axioms crossing_hopf
#print axioms crossing_right_phase
#print axioms crossing_transports_escrow
#print axioms exchange_doubling_forces_zero
#print axioms exchange_at_next_woven_return
#print axioms woven_departures_detect_escrow
#print axioms normalized_endpoint_allows_any_gain
