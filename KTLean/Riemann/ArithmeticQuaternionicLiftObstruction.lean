import KTLean.Riemann.ArithmeticSymmetryObstruction
import KTLean.Riemann.QuaternionicHopfEscrow
import Mathlib.Tactic

/-!
# Module 22 — Arithmetic–Quaternionic Lift Obstruction

Formal status: a finite arithmetic/group-theoretic no-go theorem.

The four odd unit classes modulo eight form a Klein four-group:

    {1,3,5,7} under multiplication mod 8  ≅  C₂ × C₂.

`ArithmeticSymmetryObstruction` encoded that multiplication as the
componentwise Boolean XOR law `phaseCompose` on `BitPhase`.

Modules 17–21 developed the multiplicative unit-quaternion gauge labels
on Hopf fibers. This module asks whether we can inject the ENTIRE odd
residue group into those gauge labels in a multiplication-preserving way.

The answer is NO. Every element of the mod-8 unit group squares to the
identity, whereas the only unit-quaternion solutions of u² = 1 are
u = 1 and u = -1. A multiplicative homomorphism therefore has image
of cardinality at most two, so it cannot faithfully encode four phases.

We also construct an honest but NONINJECTIVE homomorphism through one
of the two Boolean coordinates, confirming the no-go is specifically
about faithful homomorphisms, not arbitrary maps or trivial images.

Research implication (NOT a theorem in this file): the well-known
quaternion group Q₈ is a possible CENTRAL EXTENSION of the mod-8
Klein group, since Q₈ / {±1} ≅ C₂ × C₂. A projective lift / central
extension will require an explicit construction and proof in later work.

## Hilbert context

Hilbert's Eighth Problem: this result involves only residue classes
modulo eight. It proves nothing about primes, Dirichlet L-functions,
zeta zeros, or RH.

Hilbert–Pólya: neither a spectral operator nor a self-adjointness
property is constructed. The obstruction disciplines possible algebraic
interfaces, rather than completing the arithmetic-to-analytic bridge.

Hilbert's Sixth Problem: there is no claim that Hopf gauge labels are
physical states or that a physical projection is forced by KT axioms.
-/

namespace KTLean.Riemann

/-- Every element of the odd-unit residue group modulo eight has order
    dividing two, in the established Boolean phase coordinates. -/
theorem bit_phase_self_compose (p : BitPhase) :
    phaseCompose p p = (false, false) := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- A quaternion with unit quadratic norm cannot be zero. -/

theorem quaternionic_norm_one_nonzero (u : UnitQuaternion) :
    (u.1 : HQ) ≠ 0 := by
  intro hzero
  have hnorm := u.2
  rw [hzero, Quaternion.normSq.map_zero] at hnorm
  norm_num at hnorm


/-- Quaternion multiplication has no zero divisors over the reals.
    The proof invokes the left-multiplication injectivity theorem of
    the existing quaternionic composition witness. -/
theorem quaternionic_no_zero_divisors (a b : HQ)
    (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hzero : a * b = a * (0 : HQ) := by
      simpa only [mul_zero] using hab
    exact QuaternionWitness.composition_leftMul_injective ha hzero

/-- The quaternionic equation u² = 1 has exactly the two potential
    solutions +1 and -1. No quaternionic coordinate calculations or
    commutativity assumptions are needed. -/
theorem quaternionic_square_one_classification (u : HQ)
    (hsq : u * u = (1 : HQ)) :
    u = (1 : HQ) ∨ u = (-1 : HQ) := by
  have hfactor : (u - 1) * (u + 1) = (0 : HQ) := by
    calc
      (u - 1) * (u + 1) = u * u - 1 := by
        simp only [sub_mul, mul_add, mul_one, one_mul]
        abel
      _ = 0 := by rw [hsq]; simp
  rcases quaternionic_no_zero_divisors _ _ hfactor with hleft | hright
  · left
    exact sub_eq_zero.mp hleft
  · right
    calc
      u = u + 1 - 1 := by simp
      _ = (0 : HQ) - 1 := by rw [hright]
      _ = -1 := by simp

/-- A homomorphism of mod-8 odd phases into the unit-quaternion labels:
    arithmetic XOR composition must map to quaternion multiplication.
    NO injectivity is required in this definition. -/
def IsQuaternionicPhaseHom (f : BitPhase → UnitQuaternion) : Prop :=
  ∀ p q : BitPhase,
    f (phaseCompose p q) = unitQuaternionProduct (f p) (f q)

/-- Every such homomorphism sends the additive-zero / residue-one phase
    to the identity unit quaternion. -/
theorem quaternionic_phase_hom_identity
    (f : BitPhase → UnitQuaternion)
    (hf : IsQuaternionicPhaseHom f) :
    f (false, false) = quaternionUnitOne := by
  have hsq := congrArg (fun u : UnitQuaternion => u.1)
    (hf (false, false) (false, false))
  change (f (false, false)).1 =
    (f (false, false)).1 * (f (false, false)).1 at hsq
  have hnonzero : (f (false, false)).1 ≠ 0 :=
    quaternionic_norm_one_nonzero (f (false, false))
  have hleft : (f (false, false)).1 * (1 : HQ) =
      (f (false, false)).1 * (f (false, false)).1 := by
    simpa only [mul_one] using hsq
  have heq : (1 : HQ) = (f (false, false)).1 :=
    QuaternionWitness.composition_leftMul_injective hnonzero hleft
  apply Subtype.ext
  exact heq.symm

/-- Images of mod-8 odd phases must square to the quaternionic identity. -/
theorem quaternionic_phase_hom_square_one
    (f : BitPhase → UnitQuaternion)
    (hf : IsQuaternionicPhaseHom f) (p : BitPhase) :
    (f p).1 * (f p).1 = (1 : HQ) := by
  have h := hf p p
  rw [bit_phase_self_compose p, quaternionic_phase_hom_identity f hf] at h
  have hval := congrArg (fun u : UnitQuaternion => u.1) h
  change (1 : HQ) = (f p).1 * (f p).1 at hval
  exact hval.symm

/-- If a phase homomorphism were injective, every NONIDENTITY phase
    would have to map to the sole nonidentity quaternionic involution,
    namely -1. This forces a collision among the three such phases. -/
theorem quaternionic_phase_hom_nonidentity_minus
    (f : BitPhase → UnitQuaternion)
    (hf : IsQuaternionicPhaseHom f)
    (hinj : Function.Injective f)
    (p : BitPhase) (hp : p ≠ (false, false)) :
    f p = quaternionUnitMinus := by
  rcases quaternionic_square_one_classification (f p).1
    (quaternionic_phase_hom_square_one f hf p) with hplus | hminus
  · have hfp : f p = quaternionUnitOne := by
      apply Subtype.ext
      exact hplus
    have hpeq : p = (false, false) :=
      hinj (hfp.trans (quaternionic_phase_hom_identity f hf).symm)
    exact (hp hpeq).elim
  · apply Subtype.ext
    exact hminus

/-- MAIN NO-GO: the four odd residues modulo eight cannot embed
    faithfully as a subgroup of unit quaternions while preserving
    multiplication. In other words, C₂ × C₂ does NOT embed in S³. -/
theorem no_faithful_odd_mod8_quaternionic_phase_hom :
    ¬ ∃ f : BitPhase → UnitQuaternion,
        IsQuaternionicPhaseHom f ∧ Function.Injective f := by
  rintro ⟨f, hf, hinj⟩
  have ha : f (true, false) = quaternionUnitMinus :=
    quaternionic_phase_hom_nonidentity_minus f hf hinj
      (true, false) (by decide)
  have hb : f (false, true) = quaternionUnitMinus :=
    quaternionic_phase_hom_nonidentity_minus f hf hinj
      (false, true) (by decide)
  have hcollision : ((true, false) : BitPhase) = (false, true) :=
    hinj (ha.trans hb.symm)
  exact (by decide : ((true, false) : BitPhase) ≠ (false, true)) hcollision

/-- The sign embedding of a single Boolean bit into {+1,-1}. -/
noncomputable def bitQuaternionSign (b : Bool) : UnitQuaternion :=
  if b then quaternionUnitMinus else quaternionUnitOne

/-- A *nonfaithful* quaternionic phase homomorphism is possible:
    Boolean XOR corresponds to multiplication of quaternionic signs. -/
theorem bitQuaternionSign_xor (a b : Bool) :
    bitQuaternionSign (Bool.xor a b) =
      unitQuaternionProduct (bitQuaternionSign a) (bitQuaternionSign b) := by
  cases a <;> cases b <;>
    simp [bitQuaternionSign, quaternionUnit_one_product,
      quaternionUnit_product_one, quaternionUnit_minus_square]

/-- Forget the high mod-8 coordinate and retain only the low sign. -/
noncomputable def lowBitQuaternionicPhase (p : BitPhase) : UnitQuaternion :=
  bitQuaternionSign p.1

/-- The low-sign map is a genuine multiplicative homomorphism. -/
theorem lowBitQuaternionicPhase_hom :
    IsQuaternionicPhaseHom lowBitQuaternionicPhase := by
  intro p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  change bitQuaternionSign (Bool.xor a c) =
    unitQuaternionProduct (bitQuaternionSign a) (bitQuaternionSign c)
  exact bitQuaternionSign_xor a c

/-- The low-sign homomorphism is not injective: it forgets the high bit. -/
theorem lowBitQuaternionicPhase_not_injective :
    ¬ Function.Injective lowBitQuaternionicPhase := by
  intro hinj
  have hcollision : ((false, false) : BitPhase) = (false, true) :=
    hinj (by rfl)
  exact (by decide : ((false, false) : BitPhase) ≠ (false, true)) hcollision

end KTLean.Riemann

#print axioms KTLean.Riemann.bit_phase_self_compose
#print axioms KTLean.Riemann.quaternionic_no_zero_divisors
#print axioms KTLean.Riemann.quaternionic_square_one_classification
#print axioms KTLean.Riemann.quaternionic_phase_hom_identity
#print axioms KTLean.Riemann.quaternionic_phase_hom_square_one
#print axioms KTLean.Riemann.quaternionic_phase_hom_nonidentity_minus
#print axioms KTLean.Riemann.no_faithful_odd_mod8_quaternionic_phase_hom
#print axioms KTLean.Riemann.lowBitQuaternionicPhase_hom
#print axioms KTLean.Riemann.lowBitQuaternionicPhase_not_injective
