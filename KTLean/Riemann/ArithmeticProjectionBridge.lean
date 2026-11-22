import KTLean.CayleyDicksonQuaternion
import Mathlib.Tactic

/-!
# Arithmetic Projection Bridge

Formal status: exact arithmetic reconstruction plus a conditional
homomorphism into the existing two-block routing table.

No identification with physical spacetime, octonionic projection,
ternary control, or the Riemann zeta function is asserted.
-/

namespace KTLean.Riemann

/-- The two non-parity bits of an odd integer modulo eight. -/
def lowBit (n : Nat) : Nat := (n / 2) % 2
def highBit (n : Nat) : Nat := (n / 4) % 2

/-- Encode two bits as an odd residue representative. -/
def phaseCode (a b : Nat) : Nat := 1 + 2 * a + 4 * b

theorem lowBit_lt (n : Nat) : lowBit n < 2 := by
  unfold lowBit
  exact Nat.mod_lt _ (by decide)

theorem highBit_lt (n : Nat) : highBit n < 2 := by
  unfold highBit
  exact Nat.mod_lt _ (by decide)

/-- Odd residues are recovered from their two binary digits. -/
theorem odd_mod8_code (n : Nat) (hn : n % 2 = 1) :
    n % 8 = phaseCode (lowBit n) (highBit n) := by
  unfold phaseCode lowBit highBit
  omega

/-- The two-bit representation has no collisions. -/
theorem phaseCode_injective
    (a b c d : Nat)
    (ha : a < 2) (hb : b < 2)
    (hc : c < 2) (hd : d < 2)
    (h : phaseCode a b = phaseCode c d) :
    a = c ∧ b = d := by
  unfold phaseCode at h
  omega

/-- The sixteen products implement componentwise mod-two addition. -/
theorem phaseCode_mul
    (a b c d : Nat)
    (ha : a < 2) (hb : b < 2)
    (hc : c < 2) (hd : d < 2) :
    (phaseCode a b * phaseCode c d) % 8 =
      phaseCode ((a + c) % 2) ((b + d) % 2) := by
  interval_cases a <;> interval_cases b <;>
    interval_cases c <;> interval_cases d <;>
    norm_num [phaseCode]

/-- A product of odd integers remains odd. -/
theorem odd_product_mod2
    (m n : Nat) (hm : m % 2 = 1) (hn : n % 2 = 1) :
    (m * n) % 2 = 1 := by
  calc
    (m * n) % 2 = ((m % 2) * (n % 2)) % 2 :=
      Nat.mul_mod m n 2
    _ = 1 := by simp [hm, hn]

/-- The two arithmetic digits multiply by componentwise mod-two addition. -/
theorem odd_phase_mul
    (m n : Nat) (hm : m % 2 = 1) (hn : n % 2 = 1) :
    lowBit (m * n) = (lowBit m + lowBit n) % 2 ∧
    highBit (m * n) = (highBit m + highBit n) % 2 := by
  have hproduct : (m * n) % 8 =
      phaseCode ((lowBit m + lowBit n) % 2)
                ((highBit m + highBit n) % 2) := by
    calc
      (m * n) % 8 = ((m % 8) * (n % 8)) % 8 :=
        Nat.mul_mod m n 8
      _ = (phaseCode (lowBit m) (highBit m) *
            phaseCode (lowBit n) (highBit n)) % 8 := by
        rw [odd_mod8_code m hm, odd_mod8_code n hn]
      _ = phaseCode ((lowBit m + lowBit n) % 2)
                      ((highBit m + highBit n) % 2) :=
        phaseCode_mul _ _ _ _
          (lowBit_lt m) (highBit_lt m)
          (lowBit_lt n) (highBit_lt n)
  have hcode :
      phaseCode (lowBit (m * n)) (highBit (m * n)) =
      phaseCode ((lowBit m + lowBit n) % 2)
                ((highBit m + highBit n) % 2) := by
    calc
      phaseCode (lowBit (m * n)) (highBit (m * n)) =
          (m * n) % 8 :=
        (odd_mod8_code (m * n)
          (odd_product_mod2 m n hm hn)).symm
      _ = _ := hproduct
  exact phaseCode_injective _ _ _ _
    (lowBit_lt (m * n)) (highBit_lt (m * n))
    (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) hcode

/-- The arithmetic visible projection discards higher octets. -/
def visiblePhase (n : Nat) : Nat × Nat :=
  (lowBit n, highBit n)

/-- Quotient by eight holds the information outside the visible octet. -/
def octetEscrow (n : Nat) : Nat := n / 8

/-- Reconstruction from the visible bits together with escrow. -/
def restoreOdd (data : (Nat × Nat) × Nat) : Nat :=
  8 * data.2 + phaseCode data.1.1 data.1.2

/-- Exact recovery of every odd natural number. -/
theorem odd_roundtrip (n : Nat) (hn : n % 2 = 1) :
    restoreOdd (visiblePhase n, octetEscrow n) = n := by
  change 8 * (n / 8) + phaseCode (lowBit n) (highBit n) = n
  rw [← odd_mod8_code n hn]
  omega

/-- Visible phase and escrow together distinguish odd inputs. -/
theorem odd_visible_escrow_injective
    {m n : Nat} (hm : m % 2 = 1) (hn : n % 2 = 1)
    (h : (visiblePhase m, octetEscrow m) =
         (visiblePhase n, octetEscrow n)) : m = n := by
  have hr := congrArg restoreOdd h
  rw [odd_roundtrip m hm, odd_roundtrip n hn] at hr
  exact hr

/-- Visible phase alone is not injective: 1 and 9 agree. -/
theorem visiblePhase_not_injective :
    ¬ Function.Injective visiblePhase := by
  intro h
  have hbad : (1 : Nat) = 9 := h (by decide)
  omega

/-- Route either arithmetic bit into the two-block carrier. -/
def lowRoute (n : Nat) : CayleyDicksonQuaternion.Block :=
  if lowBit n = 0 then
    CayleyDicksonQuaternion.Block.first
  else
    CayleyDicksonQuaternion.Block.second

def highRoute (n : Nat) : CayleyDicksonQuaternion.Block :=
  if highBit n = 0 then
    CayleyDicksonQuaternion.Block.first
  else
    CayleyDicksonQuaternion.Block.second

private theorem route_bits (a b : Nat)
    (ha : a < 2) (hb : b < 2) :
    (if (a + b) % 2 = 0 then
      CayleyDicksonQuaternion.Block.first
     else CayleyDicksonQuaternion.Block.second) =
      CayleyDicksonQuaternion.cdRoute
        (if a = 0 then CayleyDicksonQuaternion.Block.first
         else CayleyDicksonQuaternion.Block.second)
        (if b = 0 then CayleyDicksonQuaternion.Block.first
         else CayleyDicksonQuaternion.Block.second) := by
  interval_cases a <;> interval_cases b <;> decide

/-- Low-bit arithmetic composition agrees with Cayley-Dickson routing. -/
theorem lowRoute_mul
    (m n : Nat) (hm : m % 2 = 1) (hn : n % 2 = 1) :
    lowRoute (m * n) =
      CayleyDicksonQuaternion.cdRoute (lowRoute m) (lowRoute n) := by
  unfold lowRoute
  rw [(odd_phase_mul m n hm hn).1]
  exact route_bits _ _ (lowBit_lt m) (lowBit_lt n)

/-- High-bit arithmetic composition also agrees with the same routing. -/
theorem highRoute_mul
    (m n : Nat) (hm : m % 2 = 1) (hn : n % 2 = 1) :
    highRoute (m * n) =
      CayleyDicksonQuaternion.cdRoute (highRoute m) (highRoute n) := by
  unfold highRoute
  rw [(odd_phase_mul m n hm hn).2]
  exact route_bits _ _ (highBit_lt m) (highBit_lt n)

/-- Multiplicative compatibility does not choose a unique route map. -/
theorem routes_not_unique : lowRoute 3 ≠ highRoute 3 := by
  decide

/-- Every odd residue modulo eight is self-inverse. -/
theorem phaseCode_square
    (a b : Nat) (ha : a < 2) (hb : b < 2) :
    (phaseCode a b * phaseCode a b) % 8 = 1 := by
  rw [phaseCode_mul a b a b ha hb ha hb]
  have h1 : (a + a) % 2 = 0 := by omega
  have h2 : (b + b) % 2 = 0 := by omega
  rw [h1, h2]
  rfl

theorem odd_square_mod8 (n : Nat) (hn : n % 2 = 1) :
    (n * n) % 8 = 1 := by
  calc
    (n * n) % 8 = ((n % 8) * (n % 8)) % 8 :=
      Nat.mul_mod n n 8
    _ = (phaseCode (lowBit n) (highBit n) *
          phaseCode (lowBit n) (highBit n)) % 8 := by
      rw [odd_mod8_code n hn]
    _ = 1 := phaseCode_square _ _ (lowBit_lt n) (highBit_lt n)

end KTLean.Riemann

#print axioms KTLean.Riemann.odd_mod8_code
#print axioms KTLean.Riemann.phaseCode_mul
#print axioms KTLean.Riemann.odd_phase_mul
#print axioms KTLean.Riemann.odd_roundtrip
#print axioms KTLean.Riemann.odd_visible_escrow_injective
#print axioms KTLean.Riemann.lowRoute_mul
#print axioms KTLean.Riemann.highRoute_mul
#print axioms KTLean.Riemann.routes_not_unique
#print axioms KTLean.Riemann.odd_square_mod8
