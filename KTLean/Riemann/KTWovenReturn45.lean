import KTLean.Riemann.LoomEvolvingAddresses28
import KTLean.AdmissibleOperation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Riemann Module 45 — First returns of a woven Fano–Pascal observation

This test uses the existing cyclic Fano successor, Pascal row shift, packet
exchange and joint interaction. We choose columns 0 and 4 and start at row 4
so both packet addresses lie inside the triangle. A closure is the return of
the joint interaction to Fano point 3 with inactive triadic control.
-/

namespace KTLean.Riemann.KTWovenReturn45

open YangBaxterForcingIntertwinedOperation

private def packet (x : Fano.Point) (row column : ℕ) : LoomPacket :=
  { fanoAddress := x, pascalAddress := ⟨row, column⟩, payload := ⟨.zero, .zero⟩ }

private def pointAt (n : ℕ) : Fano.Point := ⟨n % 7, Nat.mod_lt _ (by decide)⟩

private theorem pointAt_succ (n : ℕ) :
    pointAt (n + 1) = AdmissibleOperation.successorPoint (pointAt n) := by
  apply Fin.ext
  change (n + 1) % 7 = (n % 7 + 1) % 7
  omega

def pairAt (n : ℕ) : LoomPacket × LoomPacket :=
  (packet (pointAt n) n 0, packet (AdmissibleOperation.successorPoint (pointAt n)) n 4)

def dynamics : LoomAddressDynamics :=
  { loomPascalRowShift with fano := AdmissibleOperation.successorPoint }

/-- Consecutive samples lie on one orbit of the selected packet evolution. -/
theorem pairAt_succ (n : ℕ) :
    loomMapPair (evolveLoom dynamics) (pairAt n) = pairAt (n + 1) := by
  unfold pairAt
  rw [pointAt_succ]
  rfl

/-- The update commutes with packet exchange, and exchanging the two packets
preserves the entire joint observation. -/
theorem exchange_compatible (p : LoomPacket × LoomPacket) :
    loomMapPair (evolveLoom dynamics) (loomExchange p) =
      loomExchange (loomMapPair (evolveLoom dynamics) p) ∧
    interactionValue (loomExchange p) = interactionValue p :=
  ⟨evolveLoom_exchange_commutes _ _, interactionValue_wovenExchange _⟩

def Closes (n : ℕ) : Prop := interactionValue (pairAt n) = (3, .inactive)

private theorem coefficient_mod_three (n : ℕ) :
    n.choose 4 % 3 = ((n % 3) * ((n / 3) % 3)) % 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := n) (k := 4)
  change n.choose 4 % 3 = _ % 3 at h
  norm_num at h
  rw [h, Nat.mul_mod]

private theorem pascal_cancellation (n : ℕ) :
    PascalForcingTriadicAddition.add (PascalMod3.control n 0) (PascalMod3.control n 4) =
      .inactive ↔ n % 9 = 5 ∨ n % 9 = 7 := by
  simp only [PascalMod3.control, Nat.choose_zero_right, PascalMod3.controlOfNat_one]
  unfold PascalMod3.controlOfNat
  rw [coefficient_mod_three]
  have ha : n % 3 = (n % 9) % 3 := by omega
  have hb : n / 3 % 3 = (n % 9) / 3 := by omega
  rw [ha, hb]
  generalize he : n % 9 = r
  have hr : r < 9 := he ▸ Nat.mod_lt _ (by decide)
  interval_cases r <;> decide

/-- Complete classification of closure rows. -/
theorem closes_iff (n : ℕ) : Closes n ↔ n % 63 = 7 ∨ n % 63 = 14 := by
  have hf : ∀ a : Fano.Point,
      Fano.complete a (AdmissibleOperation.successorPoint a) = 3 ↔ a.val = 0 := by decide
  change (Fano.complete (pointAt n) (AdmissibleOperation.successorPoint (pointAt n)),
    PascalForcingTriadicAddition.add (PascalMod3.control n 0) (PascalMod3.control n 4)) =
      (3, .inactive) ↔ _
  rw [Prod.mk.injEq, hf, pascal_cancellation]
  change (n % 7 = 0 ∧ (n % 9 = 5 ∨ n % 9 = 7)) ↔ _
  omega

def FirstReturn (n gap : ℕ) : Prop :=
  Closes n ∧ 0 < gap ∧ Closes (n + gap) ∧
    ∀ j, 0 < j → j < gap → ¬ Closes (n + j)

/-- At a closure the row address already carried by each packet lets us
read column 1. This single trit determines the next first return. -/
theorem next_return_from_row (n : ℕ) (hn : Closes n) :
    FirstReturn n (if PascalMod3.control n 1 = .positive then 7 else 56) := by
  have h := (closes_iff n).mp hn
  have digit : PascalMod3.control n 1 = .positive ↔ n % 3 = 1 := by
    simp only [PascalMod3.control, Nat.choose_one_right]
    unfold PascalMod3.controlOfNat
    have hlt := Nat.mod_lt n (by decide : 0 < 3)
    generalize he : n % 3 = r at *
    interval_cases r <;> decide
  by_cases hp : PascalMod3.control n 1 = .positive
  · have hd := digit.mp hp
    simp only [if_pos hp, FirstReturn, closes_iff]
    exact ⟨h, by decide, by omega, by intros; omega⟩
  · have hd := mt digit.mpr hp
    simp only [if_neg hp, FirstReturn, closes_iff]
    exact ⟨h, by decide, by omega, by intros; omega⟩

/-- Two successive closures have identical joint observations and opposite
triadic controls on the immediately following step. -/
theorem different_departures :
    interactionValue (pairAt 7) = interactionValue (pairAt 14) ∧
    (interactionValue (pairAt 8)).2 = .negative ∧
    (interactionValue (pairAt 15)).2 = .positive := by decide

/-- Any clock whose tick cost depends only on phase has equal elapsed time
on an interval and on its translation by one 63-step period. -/
theorem phase_clock_repeats_interval (t cost : ℕ → ℝ)
    (tick : ∀ n, t (n+1) - t n = cost (n % 63)) (n d : ℕ) :
    t (n+63+d) - t (n+63) = t (n+d) - t n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hl := tick (n+63+d)
    have hr := tick (n+d)
    have hphase : (n+63+d) % 63 = (n+d) % 63 := by omega
    rw [hphase] at hl
    simp only [Nat.add_succ]
    linarith

/-- Four broad ordinate bounds conflict with any period-63 phase clock
on four successive returns n, n+d, n+63, n+63+d. The bounds are hypotheses;
this statement covers either starting phase and any fixed tick origin. -/
theorem four_ordinate_bounds_exclude_phase_clock (t cost : ℕ → ℝ)
    (tick : ∀ n, t (n+1) - t n = cost (n % 63)) (n d : ℕ)
    (one : t n < 15) (two : 21 < t (n+d))
    (three : 25 < t (n+63)) (four : t (n+63+d) < 31) : False := by
  linarith [phase_clock_repeats_interval t cost tick n d]

end KTLean.Riemann.KTWovenReturn45

open KTLean.Riemann.KTWovenReturn45

#print axioms pairAt_succ
#print axioms exchange_compatible
#print axioms closes_iff
#print axioms next_return_from_row
#print axioms different_departures
#print axioms four_ordinate_bounds_exclude_phase_clock
