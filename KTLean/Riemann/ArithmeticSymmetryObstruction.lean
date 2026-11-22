import KTLean.Riemann.ArithmeticProjectionBridge
import Mathlib.Tactic

/-!
# Arithmetic Symmetry Obstruction

Formal status: an arithmetic obstruction to selecting a distinguished
nontrivial routing map from the multiplicative odd-residue structure alone.

The odd units modulo eight form a two-bit group. Swapping the bits and
applying a shear preserve its multiplication. A homomorphism from that group
to the two-block Cayley-Dickson routing group which is invariant under both
symmetries must be trivial.

The richer arithmetic operation of reduction modulo four *does* distinguish
the low-bit route from the high-bit route. That extra structure is supplied
by the integers, not independently derived from KT projection dynamics.

No physical 8D-to-4D projection or RH claim is made here.
-/

namespace KTLean.Riemann

abbrev BitPhase := Bool × Bool
abbrev RouteBlock := CayleyDicksonQuaternion.Block

/-- Multiplication of odd residues modulo eight in two-bit coordinates. -/
def phaseCompose (x y : BitPhase) : BitPhase :=
  (Bool.xor x.1 y.1, Bool.xor x.2 y.2)

/-- Encode two Boolean coordinates as a residue in {1,3,5,7}. -/
def encodePhase (p : BitPhase) : Nat :=
  phaseCode (if p.1 then 1 else 0) (if p.2 then 1 else 0)

/-- The phase composition really is multiplication modulo eight. -/
theorem encodePhase_compose (x y : BitPhase) :
    (encodePhase x * encodePhase y) % 8 =
      encodePhase (phaseCompose x y) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The coordinate exchange. -/
def phaseSwap (p : BitPhase) : BitPhase := (p.2, p.1)

/-- A second, independent symmetry of the two-bit group. -/
def phaseShear (p : BitPhase) : BitPhase :=
  (Bool.xor p.1 p.2, p.2)

theorem phaseSwap_involutive (p : BitPhase) :
    phaseSwap (phaseSwap p) = p := by
  rcases p with ⟨a, b⟩
  rfl

theorem phaseShear_involutive (p : BitPhase) :
    phaseShear (phaseShear p) = p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- Swapping coordinates preserves the multiplicative group law. -/
theorem phaseSwap_hom (x y : BitPhase) :
    phaseSwap (phaseCompose x y) =
      phaseCompose (phaseSwap x) (phaseSwap y) := by
  rfl

/-- Shearing coordinates also preserves the multiplicative group law. -/
theorem phaseShear_hom (x y : BitPhase) :
    phaseShear (phaseCompose x y) =
      phaseCompose (phaseShear x) (phaseShear y) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Convert a Boolean phase coordinate to a Cayley-Dickson block. -/
def bitBlock : Bool → RouteBlock
  | false => CayleyDicksonQuaternion.Block.first
  | true  => CayleyDicksonQuaternion.Block.second

def lowPhaseRoute (p : BitPhase) : RouteBlock := bitBlock p.1
def highPhaseRoute (p : BitPhase) : RouteBlock := bitBlock p.2

def IsPhaseRouteHom (r : BitPhase → RouteBlock) : Prop :=
  ∀ x y, r (phaseCompose x y) =
    CayleyDicksonQuaternion.cdRoute (r x) (r y)

/-- Both coordinate maps respect the two-block composition law. -/
theorem lowPhaseRoute_hom : IsPhaseRouteHom lowPhaseRoute := by
  intro x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases a <;> cases c <;> rfl

theorem highPhaseRoute_hom : IsPhaseRouteHom highPhaseRoute := by
  intro x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases b <;> cases d <;> rfl

/-- The arithmetic symmetry interchanges the competing routes. -/
theorem phaseSwap_exchanges_routes (p : BitPhase) :
    lowPhaseRoute (phaseSwap p) = highPhaseRoute p ∧
    highPhaseRoute (phaseSwap p) = lowPhaseRoute p := by
  exact ⟨rfl, rfl⟩

/-- The competing routes are genuinely different. -/
theorem phaseRoutes_differ :
    lowPhaseRoute (true, false) ≠
      highPhaseRoute (true, false) := by
  decide

/-- The Cayley-Dickson two-block routing squares to its identity. -/
private theorem cdRoute_self (b : RouteBlock) :
    CayleyDicksonQuaternion.cdRoute b b =
      CayleyDicksonQuaternion.Block.first := by
  cases b <;> rfl

/--
A route compatible with multiplication and invariant under both generating
coordinate symmetries has no nontrivial content: every phase routes to the
first block.
-/
theorem fully_symmetric_phase_route_trivial
    (r : BitPhase → RouteBlock)
    (hmul : IsPhaseRouteHom r)
    (hswap : ∀ p, r (phaseSwap p) = r p)
    (hshear : ∀ p, r (phaseShear p) = r p) :
    ∀ p, r p = CayleyDicksonQuaternion.Block.first := by
  let e : BitPhase := (false, false)
  let a : BitPhase := (true, false)
  let b : BitPhase := (false, true)
  let c : BitPhase := (true, true)
  have he : r e = CayleyDicksonQuaternion.Block.first := by
    have h := hmul e e
    change r e = CayleyDicksonQuaternion.cdRoute (r e) (r e) at h
    rw [cdRoute_self] at h
    exact h
  have hab : r a = r b := by
    have h := hswap a
    change r b = r a at h
    exact h.symm
  have hcb : r c = r b := by
    have h := hshear b
    change r c = r b at h
    exact h
  have hc : r c = CayleyDicksonQuaternion.Block.first := by
    have h := hmul a b
    change r c = CayleyDicksonQuaternion.cdRoute (r a) (r b) at h
    rw [hab, cdRoute_self] at h
    exact h
  have hb : r b = CayleyDicksonQuaternion.Block.first :=
    hcb.symm.trans hc
  have ha : r a = CayleyDicksonQuaternion.Block.first :=
    hab.trans hb
  intro p
  rcases p with ⟨u, v⟩
  cases u <;> cases v
  · exact he
  · exact hb
  · exact ha
  · exact hc

/-- The low-bit route depends only on reduction modulo four. -/
theorem lowBit_mod4 (n : Nat) :
    lowBit (n % 4) = lowBit n := by
  unfold lowBit
  omega

theorem lowRoute_factors_mod4 (n : Nat) :
    lowRoute (n % 4) = lowRoute n := by
  unfold lowRoute
  rw [lowBit_mod4]

/-- The high-bit route cannot factor through reduction modulo four. -/
theorem highRoute_not_factors_mod4 :
    ¬ ∃ f : Nat → RouteBlock,
        ∀ n : Nat, highRoute n = f (n % 4) := by
  rintro ⟨f, hf⟩
  have h : highRoute 1 = highRoute 5 :=
    (hf 1).trans (hf 5).symm
  exact (by decide : highRoute 1 ≠ highRoute 5) h

end KTLean.Riemann

#print axioms KTLean.Riemann.encodePhase_compose
#print axioms KTLean.Riemann.phaseSwap_hom
#print axioms KTLean.Riemann.phaseShear_hom
#print axioms KTLean.Riemann.lowPhaseRoute_hom
#print axioms KTLean.Riemann.highPhaseRoute_hom
#print axioms KTLean.Riemann.phaseSwap_exchanges_routes
#print axioms KTLean.Riemann.fully_symmetric_phase_route_trivial
#print axioms KTLean.Riemann.lowRoute_factors_mod4
#print axioms KTLean.Riemann.highRoute_not_factors_mod4
