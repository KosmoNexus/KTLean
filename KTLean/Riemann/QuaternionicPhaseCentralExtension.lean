import KTLean.Riemann.ArithmeticQuaternionicLiftObstruction
import Mathlib.Tactic

/-!
# Module 23 — A Quaternion-Group Central Extension of the Odd Mod-8 Phases

Formal status: a finite signed normal-form construction of the quaternion
GROUP Q8, with an exact quotient onto the mod-8 phase group C2 x C2.

Module 22 ruled out an injective, multiplication-preserving map from all
four odd residue classes modulo eight to unit quaternions. That theorem
motivates the opposite direction: an eight-element, noncommutative group
with a two-element central sign kernel and four projected arithmetic phases.

We give an EXPLICIT signed normal form for the familiar presentation

    Q8 = { ±1, ±i, ±j, ±k },
    i^2 = j^2 = k^2 = -1,   ij = k,   ji = -k.

The normal form uses a sign s and a phase p=(a,b) in BitPhase. It is the
signed expression (-1)^s * i^a * j^b. Its multiplication has a precise
Boolean cocycle (the sign correction needed for i^2=j^2=-1 and ji=-ij):

    sigma((a,b),(c,d)) = (a*c) XOR (b*d) XOR (b*c).

This file proves the eight-element multiplication law, associativity,
identity, inverses, noncommuting generators, central sign, exact two-point
fibers and an equivalence of the sign quotient with BitPhase. It also
proves that the natural section choosing positive signs is NOT a group
homomorphism: a projective lift differs from an ordinary one.

IMPORTANT PRECISION: this module constructs the finite *signed normal-form
presentation* of Q8. Identifying these eight normal forms with the concrete
unit quaternions in the earlier Hopf modules is a separate theorem, not
asserted here. The quotient is an algebraic structure, not a map into the
Riemann zeta function or a proof of RH.

Hilbert's Eighth Problem: the quotient identifies odd residues mod eight,
not primes or analytic zeros; an arithmetic-to-analytic bridge is still absent.
Hilbert-Polya: no spectral operator or self-adjointness claim is made.
Hilbert's Sixth Problem: no physical identification is asserted.

All identities are checked through ordinary Lean proofs and Boolean case
analysis. No native evaluation or new logical axioms are used.
-/

namespace KTLean.Riemann

/-- Eight signed normal forms: one sign bit and two arithmetic phase bits. -/
abbrev Q8Phase := Bool × BitPhase

/-- Boolean sign acquired when multiplying i^a j^b with i^c j^d. -/
def q8Twist (p q : BitPhase) : Bool :=
  Bool.xor
    (Bool.xor (Bool.and p.1 q.1) (Bool.and p.2 q.2))
    (Bool.and p.2 q.1)

/-- Multiplication in Q8 signed normal form. The phase multiplies by XOR,
    while the sign remembers the noncommutativity and imaginary squares. -/
def q8Product (x y : Q8Phase) : Q8Phase :=
  (Bool.xor (Bool.xor x.1 y.1) (q8Twist x.2 y.2),
    phaseCompose x.2 y.2)

/-- The identity, the central minus-one, and three positive representatives. -/
def q8One : Q8Phase := (false, (false, false))
def q8MinusOne : Q8Phase := (true, (false, false))
def q8I : Q8Phase := (false, (true, false))
def q8J : Q8Phase := (false, (false, true))
def q8K : Q8Phase := (false, (true, true))

/-- The signed normal-form carrier has exactly eight elements. -/
theorem q8_cardinality : Fintype.card Q8Phase = 8 := by decide

/-- The sign correction is a two-cocycle on the mod-eight phase group. -/
theorem q8_twist_cocycle (p q r : BitPhase) :
    Bool.xor (q8Twist p q) (q8Twist (phaseCompose p q) r) =
      Bool.xor (q8Twist q r) (q8Twist p (phaseCompose q r)) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  rcases r with ⟨e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> rfl

/-- The signed quaternion-group multiplication is associative. -/
theorem q8_product_assoc (x y z : Q8Phase) :
    q8Product (q8Product x y) z = q8Product x (q8Product y z) := by
  rcases x with ⟨sx, ⟨ax, bx⟩⟩
  rcases y with ⟨sy, ⟨ay, yb⟩⟩
  rcases z with ⟨sz, ⟨az, bz⟩⟩
  cases sx <;> cases ax <;> cases bx <;>
    cases sy <;> cases ay <;> cases yb <;>
    cases sz <;> cases az <;> cases bz <;> rfl

/-- The chosen identity is a left identity. -/
theorem q8_one_product (x : Q8Phase) : q8Product q8One x = x := by
  rcases x with ⟨s, ⟨a, b⟩⟩
  cases s <;> cases a <;> cases b <;> rfl

/-- The chosen identity is a right identity. -/
theorem q8_product_one (x : Q8Phase) : q8Product x q8One = x := by
  rcases x with ⟨s, ⟨a, b⟩⟩
  cases s <;> cases a <;> cases b <;> rfl

/-- Each signed form has an explicit inverse (the negative for nonzero
    phases, itself for the two scalar phases). -/
def q8Inverse (x : Q8Phase) : Q8Phase :=
  if x.2 = (false, false) then x else q8Product q8MinusOne x

/-- Explicit left inverse. -/
theorem q8_inverse_left (x : Q8Phase) :
    q8Product (q8Inverse x) x = q8One := by
  rcases x with ⟨s, ⟨a, b⟩⟩
  cases s <;> cases a <;> cases b <;> decide

/-- Explicit right inverse. -/
theorem q8_inverse_right (x : Q8Phase) :
    q8Product x (q8Inverse x) = q8One := by
  rcases x with ⟨s, ⟨a, b⟩⟩
  cases s <;> cases a <;> cases b <;> decide

/-- The central sign is nontrivial and of order two. -/
theorem q8_minus_one_nontrivial : q8MinusOne ≠ q8One := by decide

theorem q8_minus_one_square :
    q8Product q8MinusOne q8MinusOne = q8One := by decide

/-- Multiplication by the central sign commutes with everything. -/
theorem q8_minus_one_central (x : Q8Phase) :
    q8Product q8MinusOne x = q8Product x q8MinusOne := by
  rcases x with ⟨s, ⟨a, b⟩⟩
  cases s <;> cases a <;> cases b <;> rfl

/-- The concrete generator relations of the quaternion group. -/
theorem q8_generators_square_minus :
    q8Product q8I q8I = q8MinusOne ∧
    q8Product q8J q8J = q8MinusOne ∧
    q8Product q8K q8K = q8MinusOne := by decide

theorem q8_i_j_multiplication :
    q8Product q8I q8J = q8K ∧
    q8Product q8J q8I = q8Product q8MinusOne q8K := by decide

/-- Q8 genuinely fails commutativity, unlike the projected phase group. -/
theorem q8_noncommutative :
    q8Product q8I q8J ≠ q8Product q8J q8I := by decide

/-- Forgetting the sign leaves the two arithmetic phase bits. -/
def q8Projection (x : Q8Phase) : BitPhase := x.2

/-- The arithmetic quotient is multiplicative. -/
theorem q8_projection_hom (x y : Q8Phase) :
    q8Projection (q8Product x y) =
      phaseCompose (q8Projection x) (q8Projection y) := by rfl

/-- All four odd-unit phases occur as projected signed forms. -/
theorem q8_projection_surjective : Function.Surjective q8Projection := by
  intro p
  exact ⟨(false, p), rfl⟩

/-- Precisely the two scalar signs project to the identity phase. -/
theorem q8_projection_kernel (x : Q8Phase) :
    q8Projection x = (false, false) ↔
      x = q8One ∨ x = q8MinusOne := by
  rcases x with ⟨s, ⟨a, b⟩⟩
  cases s <;> cases a <;> cases b <;> decide

/-- Two signed states have the same phase exactly if they differ by
    the central sign (including the identity difference). -/
theorem q8_same_projection_iff_central_sign (x y : Q8Phase) :
    q8Projection x = q8Projection y ↔
      y = x ∨ y = q8Product q8MinusOne x := by
  rcases x with ⟨sx, ⟨ax, bx⟩⟩
  rcases y with ⟨sy, ⟨ay, yb⟩⟩
  cases sx <;> cases ax <;> cases bx <;>
    cases sy <;> cases ay <;> cases yb <;> decide

/-- Projected-phase equality is a multiplicative congruence. -/
theorem q8_projection_congruence
    (x x' y y' : Q8Phase)
    (hx : q8Projection x = q8Projection x')
    (hy : q8Projection y = q8Projection y') :
    q8Projection (q8Product x y) =
      q8Projection (q8Product x' y') := by
  rw [q8_projection_hom, q8_projection_hom, hx, hy]

/-- The central-sign equivalence as a Setoid for quotient formation. -/
def q8CentralSetoid : Setoid Q8Phase where
  r := fun x y => q8Projection x = q8Projection y
  iseqv := ⟨
    (by intro x; rfl),
    (by intro x y h; exact h.symm),
    (by intro x y z hxy hyz; exact hxy.trans hyz)⟩

/-- Quotient of signed normal forms by the two-element central sign. -/
abbrev Q8CentralQuotient := Quotient q8CentralSetoid

/-- Canonical class of a signed quaternion normal form. -/
def q8Class (x : Q8Phase) : Q8CentralQuotient :=
  Quotient.mk q8CentralSetoid x

/-- The quotient records exactly the two arithmetic phase bits. -/
def q8QuotientToPhase : Q8CentralQuotient → BitPhase :=
  Quotient.lift q8Projection (by
    intro x y h
    exact h)

/-- Every arithmetic phase has a chosen positive-sign representative. -/
def q8PhaseToQuotient (p : BitPhase) : Q8CentralQuotient :=
  q8Class (false, p)

/-- Projecting a chosen quotient class recovers the phase. -/
theorem q8_quotient_phase_roundtrip (p : BitPhase) :
    q8QuotientToPhase (q8PhaseToQuotient p) = p := by rfl

/-- Every central-sign quotient class is recovered from its phase. -/
theorem q8_quotient_class_roundtrip (z : Q8CentralQuotient) :
    q8PhaseToQuotient (q8QuotientToPhase z) = z := by
  refine Quotient.inductionOn z ?_
  intro x
  apply Quotient.sound
  rfl

/-- Explicit equivalence of the sign quotient with odd mod-eight phases.
    The multiplication correspondence is certified separately below. -/
def q8CentralQuotientEquiv : Q8CentralQuotient ≃ BitPhase where
  toFun := q8QuotientToPhase
  invFun := q8PhaseToQuotient
  left_inv := q8_quotient_class_roundtrip
  right_inv := q8_quotient_phase_roundtrip

/-- The induced quotient multiplication, defined through the exact phase
    equivalence rather than an assumed group identification. -/
def q8QuotientProduct (x y : Q8CentralQuotient) : Q8CentralQuotient :=
  q8PhaseToQuotient
    (phaseCompose (q8QuotientToPhase x) (q8QuotientToPhase y))

/-- Multiplication of signed normal forms descends to quotient classes. -/
theorem q8_quotient_product_compatible (x y : Q8Phase) :
    q8QuotientProduct (q8Class x) (q8Class y) =
      q8Class (q8Product x y) := by
  apply q8CentralQuotientEquiv.injective
  rfl

/-- The quotient's multiplication is precisely mod-eight multiplication
    expressed in our previously verified Boolean phase coordinates. -/
theorem q8_quotient_product_is_phase_compose (x y : Q8CentralQuotient) :
    q8QuotientToPhase (q8QuotientProduct x y) =
      phaseCompose (q8QuotientToPhase x) (q8QuotientToPhase y) := by
  rfl

/-- There is NO homomorphic positive-sign section of the quotient:
    the sign cocycle is a genuine obstruction to an ordinary lift. -/
theorem q8_positive_section_not_hom :
    ¬ ∀ p q : BitPhase,
        (false, phaseCompose p q) =
          q8Product (false, p) (false, q) := by
  intro h
  have hbad :
      (false, phaseCompose (true, false) (true, false)) ≠
        q8Product (false, (true, false)) (false, (true, false)) := by
    decide
  exact hbad (h (true, false) (true, false))

end KTLean.Riemann

#print axioms KTLean.Riemann.q8_cardinality
#print axioms KTLean.Riemann.q8_twist_cocycle
#print axioms KTLean.Riemann.q8_product_assoc
#print axioms KTLean.Riemann.q8_inverse_left
#print axioms KTLean.Riemann.q8_inverse_right
#print axioms KTLean.Riemann.q8_minus_one_central
#print axioms KTLean.Riemann.q8_generators_square_minus
#print axioms KTLean.Riemann.q8_i_j_multiplication
#print axioms KTLean.Riemann.q8_noncommutative
#print axioms KTLean.Riemann.q8_projection_hom
#print axioms KTLean.Riemann.q8_projection_surjective
#print axioms KTLean.Riemann.q8_projection_kernel
#print axioms KTLean.Riemann.q8_same_projection_iff_central_sign
#print axioms KTLean.Riemann.q8_projection_congruence
#print axioms KTLean.Riemann.q8_quotient_class_roundtrip
#print axioms KTLean.Riemann.q8_quotient_product_compatible
#print axioms KTLean.Riemann.q8_quotient_product_is_phase_compose
#print axioms KTLean.Riemann.q8_positive_section_not_hom