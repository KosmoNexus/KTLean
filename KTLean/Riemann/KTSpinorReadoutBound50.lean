import KTLean.Riemann.KTEulerProjectionInvariant49

/-!
# Module 50 companion — Complex readouts of the retained spinor

The existing quaternionic pair has eight real coordinates. This module
groups those coordinates into four complex amplitudes, without discarding
any coordinate or identifying opposite signs. Their squared magnitudes
sum to the existing full-state quadratic norm.

Every individual amplitude is therefore bounded by the full-state norm.
The same bound holds after any existing common right unit-quaternion
frame action, uniformly in the frame. A frame may depend on retained
history: no fixed-frame hypothesis is needed for this estimate.

Applying Module 49's history theorem gives the exact dyadic upper bound
on every such complex readout. This is a bound on actual readouts of the
retained carrier; no classical zero, arithmetic dilation, or canonical
scalar selector is assumed or identified here.
-/

namespace KTLean.Riemann.KTSpinorReadoutBound50

open KTEulerProjectionInvariant49
open scoped BigOperators

/-- All eight real carrier coordinates, grouped into four complex values
    in the existing quaternion basis. No scalar coordinate is selected. -/
noncomputable def spinorCoordinates (x : QuaternionicPair) : Fin 4 → ℂ :=
  ![⟨x.1.re, x.1.imI⟩, ⟨x.1.imJ, x.1.imK⟩,
    ⟨x.2.re, x.2.imI⟩, ⟨x.2.imJ, x.2.imK⟩]

/-- The four complex readouts retain exactly the full quadratic norm. -/
theorem spinorCoordinates_energy (x : QuaternionicPair) :
    (∑ k : Fin 4, ‖spinorCoordinates x k‖ ^ 2) =
      quaternionicTotalNorm x := by
  simp_rw [Complex.sq_norm]
  simp [Fin.sum_univ_succ, spinorCoordinates, Complex.normSq_mk,
    quaternionicTotalNorm, Quaternion.normSq_def']
  ring

/-- An individual complex amplitude cannot exceed the full squared norm. -/
theorem spinorCoordinate_bound (x : QuaternionicPair) (k : Fin 4) :
    ‖spinorCoordinates x k‖ ^ 2 ≤ quaternionicTotalNorm x := by
  calc
    ‖spinorCoordinates x k‖ ^ 2 ≤
        ∑ j : Fin 4, ‖spinorCoordinates x j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (‖spinorCoordinates x j‖))
        (Finset.mem_univ k)
    _ = quaternionicTotalNorm x := spinorCoordinates_energy x

/-- Grouping into complex coordinates loses no information from the carrier. -/
theorem spinorCoordinates_injective : Function.Injective spinorCoordinates := by
  intro x y h
  have h0 := congrFun h (0 : Fin 4)
  have h1 := congrFun h (1 : Fin 4)
  have h2 := congrFun h (2 : Fin 4)
  have h3 := congrFun h (3 : Fin 4)
  apply Prod.ext
  · apply Quaternion.ext
    · simpa [spinorCoordinates] using congrArg Complex.re h0
    · simpa [spinorCoordinates] using congrArg Complex.im h0
    · simpa [spinorCoordinates] using congrArg Complex.re h1
    · simpa [spinorCoordinates] using congrArg Complex.im h1
  · apply Quaternion.ext
    · simpa [spinorCoordinates] using congrArg Complex.re h2
    · simpa [spinorCoordinates] using congrArg Complex.im h2
    · simpa [spinorCoordinates] using congrArg Complex.re h3
    · simpa [spinorCoordinates] using congrArg Complex.im h3

/-- The spinorial sign remains present in the complex readouts. -/
theorem spinorCoordinates_neg (x : QuaternionicPair) :
    spinorCoordinates (-x) = fun k => -spinorCoordinates x k := by
  funext k
  fin_cases k <;> rfl

/-- The normalized carrier gives a uniform unit bound on every coordinate. -/
theorem normalized_spinorCoordinate_bound (x : QuaternionicS7) (k : Fin 4) :
    ‖spinorCoordinates x.1 k‖ ^ 2 ≤ 1 := by
  simpa only [x.2] using spinorCoordinate_bound x.1 k

/-- Read the full carrier after the already-defined unit-quaternion frame action. -/
noncomputable def framedCoordinates (v : UnitQuaternion) (x : QuaternionicPair) :
    Fin 4 → ℂ :=
  spinorCoordinates (quaternionicRightMultiply v x)

/-- The four complex amplitudes retain the same energy in every unit frame. -/
theorem framedCoordinates_energy (v : UnitQuaternion) (x : QuaternionicPair) :
    (∑ k : Fin 4, ‖framedCoordinates v x k‖ ^ 2) =
      quaternionicTotalNorm x := by
  change (∑ k : Fin 4, ‖spinorCoordinates (quaternionicRightMultiply v x) k‖ ^ 2) = _
  rw [spinorCoordinates_energy, quaternionic_rightMultiply_norm]

/-- Uniformity in the frame allows it to be supplied by the retained history. -/
theorem framedCoordinate_bound (v : UnitQuaternion) (x : QuaternionicPair)
    (k : Fin 4) :
    ‖framedCoordinates v x k‖ ^ 2 ≤ quaternionicTotalNorm x := by
  calc
    ‖framedCoordinates v x k‖ ^ 2 ≤
        quaternionicTotalNorm (quaternionicRightMultiply v x) :=
      spinorCoordinate_bound (quaternionicRightMultiply v x) k
    _ = quaternionicTotalNorm x := quaternionic_rightMultiply_norm v x

/-- Every framed amplitude obeys the full-state bound along any Module 49
    history. The frame is unrestricted and may depend on that history. -/
theorem framed_history_bound (ps : List Fano.Point) (v : UnitQuaternion)
    (x : QuaternionicPair) (k : Fin 4) :
    ‖framedCoordinates v (runHistory ps x) k‖ ^ 2 ≤
      (2 : ℝ) ^ ps.length * quaternionicTotalNorm x := by
  calc
    ‖framedCoordinates v (runHistory ps x) k‖ ^ 2 ≤
        quaternionicTotalNorm (runHistory ps x) :=
      framedCoordinate_bound v (runHistory ps x) k
    _ = (2 : ℝ) ^ ps.length * quaternionicTotalNorm x := history_energy ps x

end KTLean.Riemann.KTSpinorReadoutBound50

open KTLean.Riemann.KTSpinorReadoutBound50

#print axioms spinorCoordinates_energy
#print axioms spinorCoordinate_bound
#print axioms spinorCoordinates_injective
#print axioms spinorCoordinates_neg
#print axioms normalized_spinorCoordinate_bound
#print axioms framedCoordinates_energy
#print axioms framedCoordinate_bound
#print axioms framed_history_bound
