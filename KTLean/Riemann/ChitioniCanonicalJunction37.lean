import KTLean.Riemann.ChitioniGapNecessity36
import KTLean.PascalForcingPropagation
import KTLean.Fano

/-!
# Chitioni Test 37 — Canonical Pascal Gaps and Fano Completion

Formal status: canonical-field diagnostic and countermodel, NOT a proof of
heptaflake junction necessity and NOT an RH/zeta bridge.

Unlike Module 36, this test does not define a new gate controlling the
recurrence. It examines independently defined KTLean structures:

* PascalForcingPropagation.propagate: the two-parent, mod-3 field;
* Fano.system: the complete seven-point Steiner operation.

The canonical Pascal field produces both gaps that reactivate at the
next row and gaps that persist at the same column. The Fano completion
law is total at filled addresses too. Thus these two established
structures alone DO NOT force a requirement that Fano completion only
occur at Pascal gaps. A genuine Chitioni-necessity theorem needs an
independently derived coupling/admissibility law, not a chosen gate.
-/

namespace KTLean.Riemann.ChitioniCanonicalJunction37

open PascalMod3

/-- A canonical gap means actual inactivity in the independently
    propagated Pascal field, not a manually chosen Boolean gate. -/
def CanonicalGap (row column : Nat) : Prop :=
  PascalForcingPropagation.propagate row column = .inactive

/-- The first non-boundary Pascal gap at row 3, position 1. -/
theorem row_three_gap : CanonicalGap 3 1 := by
  exact PascalForcingPropagation.row_three_values.2.1

/-- The corresponding position at row 4 is active again. -/
theorem row_four_reactivation :
    PascalForcingPropagation.propagate 4 1 = .positive := by
  exact PascalForcingPropagation.row_four_values.2.1

/-- A genuine Pascal gap does not necessarily stay a gap under the
    canonical two-parent propagation rule. -/
theorem canonical_gap_can_reactivate :
    CanonicalGap 3 1 ∧ ¬ CanonicalGap 4 1 := by
  constructor
  · exact row_three_gap
  · intro h
    change PascalForcingPropagation.propagate 4 1 = .inactive at h
    have hp := row_four_reactivation
    rw [h] at hp
    cases hp

/-- Another gap at row 3 persists at row 4, position 2. -/
theorem row_three_other_gap : CanonicalGap 3 2 := by
  exact PascalForcingPropagation.row_three_values.2.2.1

theorem row_four_persistent_gap : CanonicalGap 4 2 := by
  exact PascalForcingPropagation.row_four_values.2.2.1

theorem canonical_gap_can_persist :
    CanonicalGap 3 2 ∧ CanonicalGap 4 2 := by
  exact ⟨row_three_other_gap, row_four_persistent_gap⟩

/-- A filled Pascal position, obtained from the same forced propagation. -/
theorem row_three_filled :
    PascalForcingPropagation.propagate 3 0 = .positive := by
  exact PascalForcingPropagation.row_three_values.1

/-- At every Pascal address the Fano operation independently has a
    unique third point. This does not assume an interface gate. -/
theorem fano_completion_total_at_every_pascal_address
    (_row _column : Nat) (x y : Fano.Point) :
    ∃! z : Fano.Point, Fano.system.Completes x y z := by
  exact Fano.pair_has_unique_completion x y

/-- The canonical Fano completion remains available at a filled
    Pascal location. This is a concrete counterexample to a universal
    gap-only rule for the *uncoupled* formal structures. -/
theorem filled_address_admits_fano_completion :
    PascalForcingPropagation.propagate 3 0 ≠ .inactive ∧
      (∃! z : Fano.Point,
        Fano.system.Completes (0 : Fano.Point) 1 z) := by
  constructor
  · rw [row_three_filled]
    decide
  · exact Fano.pair_has_unique_completion 0 1

/-- The unrestricted claim that Fano completion can occur only at
    gaps is false in the existing, uncoupled KTLean carriers. -/
theorem gap_only_fano_completion_not_forced :
    ¬ (∀ row column : Nat, ∀ x y : Fano.Point,
      (∃! z : Fano.Point, Fano.system.Completes x y z) →
        CanonicalGap row column) := by
  intro h
  have hfill : CanonicalGap 3 0 :=
    h 3 0 0 1 (Fano.pair_has_unique_completion 0 1)
  change PascalForcingPropagation.propagate 3 0 = .inactive at hfill
  have hp := row_three_filled
  rw [hfill] at hp
  cases hp

/-!
## Verdict

1. The gap is a derived feature of Pascal two-parent propagation.
2. Some canonical gaps reactivate; some persist at their addresses.
3. Fano completion is still total at filled Pascal addresses.
4. Therefore the already formalized Pascal propagation and Fano
   completion do not, in isolation, impose Chitioni's proposed gate.
5. Next obligation: locate or derive a canonical *coupling law* from
   Fano routing, Pascal control, and Tkairos that defines when an
   inter-level junction is admissible. Then test uniqueness and
   necessity of the resulting junction by removing it.
6. No zeta/xi correspondence is asserted or established.
-/

end KTLean.Riemann.ChitioniCanonicalJunction37

#print axioms KTLean.Riemann.ChitioniCanonicalJunction37.row_three_gap
#print axioms KTLean.Riemann.ChitioniCanonicalJunction37.canonical_gap_can_reactivate
#print axioms KTLean.Riemann.ChitioniCanonicalJunction37.canonical_gap_can_persist
#print axioms KTLean.Riemann.ChitioniCanonicalJunction37.fano_completion_total_at_every_pascal_address
#print axioms KTLean.Riemann.ChitioniCanonicalJunction37.filled_address_admits_fano_completion
#print axioms KTLean.Riemann.ChitioniCanonicalJunction37.gap_only_fano_completion_not_forced
