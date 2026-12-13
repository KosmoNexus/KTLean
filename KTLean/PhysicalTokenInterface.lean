import KTLean.Monad
import KTLean.GlyphStateDynamics
import Mathlib.Tactic

/-!
# Dimension signatures and positive token records

This module defines mass-length-time exponent signatures, four role labels,
and records carrying a supplied positive magnitude and a source state.
The source state is the explicitly constructed 42-by-2-by-2 product.
The theorems verify field access, cardinalities and coordinate involutions.

The dimensional signatures are assigned by the definitions. No physical
constant, spectrum, canonical magnitude or emergence theorem is derived.
-/

namespace PhysicalTokenInterface

/-
## Dimensional signatures
-/

/--
A dimensional signature in the mass-length-time basis.

The fields are integer exponents in

    M^mass * L^length * T^time.
-/
structure Signature where

  mass :
    Int

  length :
    Int

  time :
    Int

  deriving
    DecidableEq,
    Repr

/--
The dimensionless signature.
-/
def dimensionlessSignature :
    Signature where

  mass :=
    0

  length :=
    0

  time :=
    0

/--
The reduced-action signature:

    M L² T⁻¹.
-/
def actionSignature :
    Signature where

  mass :=
    1

  length :=
    2

  time :=
    -1

/--
The causal-speed signature:

    L T⁻¹.
-/
def causalSignature :
    Signature where

  mass :=
    0

  length :=
    1

  time :=
    -1

/--
The gravitational-coupling signature:

    L³ M⁻¹ T⁻².
-/
def gravitySignature :
    Signature where

  mass :=
    -1

  length :=
    3

  time :=
    -2

/--
The interaction-strength signature is dimensionless.
-/
def interactionSignature :
    Signature :=

  dimensionlessSignature

/-
## Chosen role labels
-/

/--
Four chosen role labels used to assign dimension signatures to records.
-/
inductive Role where

  | reducedAction

  | causalConversion

  | gravitationalCoupling

  | interactionStrength

  deriving
    DecidableEq,
    Repr

/--
The dimensional signature assigned by definition to each role label.
-/
def expectedSignature :
    Role →
      Signature

  | .reducedAction =>
      actionSignature

  | .causalConversion =>
      causalSignature

  | .gravitationalCoupling =>
      gravitySignature

  | .interactionStrength =>
      interactionSignature

/--
The four role labels are pairwise distinct constructors.
-/
theorem role_distinctions :
    Role.reducedAction ≠
        Role.causalConversion
      ∧
    Role.reducedAction ≠
        Role.gravitationalCoupling
      ∧
    Role.reducedAction ≠
        Role.interactionStrength
      ∧
    Role.causalConversion ≠
        Role.gravitationalCoupling
      ∧
    Role.causalConversion ≠
        Role.interactionStrength
      ∧
    Role.gravitationalCoupling ≠
        Role.interactionStrength := by

  decide

/--
An explicit finite enumeration of the four role constructors.
-/
instance roleFintype :
    Fintype Role where

  elems :=
    {
      .reducedAction,
      .causalConversion,
      .gravitationalCoupling,
      .interactionStrength
    }

  complete := by
    intro role
    cases role <;>
      simp

/--
The explicitly defined role carrier has cardinality four.
-/
theorem role_card :
    Fintype.card Role =
      4 := by

  decide

/-
## Signature separation
-/

/--
The reduced-action and causal signatures are distinct.
-/
theorem actionSignature_ne_causalSignature :
    actionSignature ≠
      causalSignature := by

  decide

/--
The reduced-action and gravitational signatures are distinct.
-/
theorem actionSignature_ne_gravitySignature :
    actionSignature ≠
      gravitySignature := by

  decide

/--
The causal and gravitational signatures are distinct.
-/
theorem causalSignature_ne_gravitySignature :
    causalSignature ≠
      gravitySignature := by

  decide

/--
The interaction token is dimensionless.
-/
theorem interactionSignature_dimensionless :
    interactionSignature =
      dimensionlessSignature := by

  rfl

/--
The three specified nonzero dimension signatures differ from the zero signature.
-/
theorem dimensional_roles_are_not_dimensionless :
    actionSignature ≠
        dimensionlessSignature
      ∧
    causalSignature ≠
        dimensionlessSignature
      ∧
    gravitySignature ≠
        dimensionlessSignature := by

  decide

/-
## Records with a supplied source state and positive magnitude
-/

/--
A token record contains a supplied source state, a chosen role label,
a supplied real magnitude, and a proof that the magnitude is positive.

The source type `KTMonad.Monad` is the defined glyph-and-two-label state
space. The dimensional signature is assigned by the role definition;
the magnitude and its positivity proof are explicit inputs.
-/
structure Token where

  source :
    KTMonad.Monad

  role :
    Role

  magnitude :
    ℝ

  magnitude_positive :
    0 < magnitude

/--
The signature assigned to a token by its chosen role label.
-/
def Token.signature
    (token : Token) :
    Signature :=

  expectedSignature token.role

/--
The token signature agrees with the role-to-signature definition.
-/
theorem Token.signature_eq_expected
    (token : Token) :
    token.signature =
      expectedSignature token.role := by

  rfl

/--
Construct a token from a supplied source state, role, magnitude, and
positivity proof.
-/
def mint
    (source : KTMonad.Monad)
    (role : Role)
    (magnitude : ℝ)
    (hPositive :
      0 < magnitude) :
    Token where

  source :=
    source

  role :=
    role

  magnitude :=
    magnitude

  magnitude_positive :=
    hPositive

/--
The constructor retains the supplied source-state record.
-/
@[simp]
theorem mint_source
    (source : KTMonad.Monad)
    (role : Role)
    (magnitude : ℝ)
    (hPositive :
      0 < magnitude) :
    (
      mint
        source
        role
        magnitude
        hPositive
    ).source =
      source := by

  rfl

/--
The constructor retains the supplied role label.
-/
@[simp]
theorem mint_role
    (source : KTMonad.Monad)
    (role : Role)
    (magnitude : ℝ)
    (hPositive :
      0 < magnitude) :
    (
      mint
        source
        role
        magnitude
        hPositive
    ).role =
      role := by

  rfl

/--
The constructed token has the signature assigned to its supplied role.
-/
@[simp]
theorem mint_signature
    (source : KTMonad.Monad)
    (role : Role)
    (magnitude : ℝ)
    (hPositive :
      0 < magnitude) :
    (
      mint
        source
        role
        magnitude
        hPositive
    ).signature =
      expectedSignature role := by

  rfl

/-
## Named token predicates
-/

/--
The predicate that a token carries the reduced-action role label.
-/
def IsHbarToken
    (token : Token) :
    Prop :=

  token.role =
    .reducedAction

/--
The predicate that a token carries the causal-conversion role label.
-/
def IsCausalToken
    (token : Token) :
    Prop :=

  token.role =
    .causalConversion

/--
The predicate that a token carries the gravitational-coupling role label.
-/
def IsGravityToken
    (token : Token) :
    Prop :=

  token.role =
    .gravitationalCoupling

/--
The predicate that a token carries the interaction-strength role label.
-/
def IsAlphaToken
    (token : Token) :
    Prop :=

  token.role =
    .interactionStrength

/--
A token with the reduced-action label has the assigned action signature.
-/
theorem hbarToken_has_action_signature
    {token : Token}
    (hToken :
      IsHbarToken token) :
    token.signature =
      actionSignature := by

  unfold IsHbarToken at hToken
  unfold Token.signature

  rw [hToken]

  rfl

/--
Every causal token has the speed signature.
-/
theorem causalToken_has_causal_signature
    {token : Token}
    (hToken :
      IsCausalToken token) :
    token.signature =
      causalSignature := by

  unfold IsCausalToken at hToken
  unfold Token.signature

  rw [hToken]

  rfl

/--
Every gravitational token has the gravitational-coupling signature.
-/
theorem gravityToken_has_gravity_signature
    {token : Token}
    (hToken :
      IsGravityToken token) :
    token.signature =
      gravitySignature := by

  unfold IsGravityToken at hToken
  unfold Token.signature

  rw [hToken]

  rfl

/--
Every alpha token is dimensionless.
-/
theorem alphaToken_is_dimensionless
    {token : Token}
    (hToken :
      IsAlphaToken token) :
    token.signature =
      dimensionlessSignature := by

  unfold IsAlphaToken at hToken
  unfold Token.signature

  rw [hToken]

  rfl

/-
## Token-family interface
-/

/--
A supplied positive-magnitude assignment indexed by source-state records
and role labels.

Both the magnitude function and the proof that every assigned value is
positive are inputs to this structure.
-/
structure Family where

  magnitude :
    KTMonad.Monad →
      Role →
        ℝ

  magnitude_positive :
    ∀
      (monad : KTMonad.Monad)
      (role : Role),
      0 <
        magnitude monad role

/--
Construct a token using the supplied family magnitude and positivity proof.
-/
def Family.token
    (family : Family)
    (monad : KTMonad.Monad)
    (role : Role) :
    Token :=

  mint
    monad
    role
    (family.magnitude monad role)
    (family.magnitude_positive monad role)

/--
A family token retains its supplied source-state record.
-/
@[simp]
theorem Family.token_source
    (family : Family)
    (monad : KTMonad.Monad)
    (role : Role) :
    (family.token monad role).source =
      monad := by

  rfl

/--
A family token carries its requested role.
-/
@[simp]
theorem Family.token_role
    (family : Family)
    (monad : KTMonad.Monad)
    (role : Role) :
    (family.token monad role).role =
      role := by

  rfl

/--
A family token carries the signature assigned to its role.
-/
@[simp]
theorem Family.token_signature
    (family : Family)
    (monad : KTMonad.Monad)
    (role : Role) :
    (family.token monad role).signature =
      expectedSignature role := by

  rfl

/-
## Source record properties
-/

/--
The explicitly defined source-state carrier has cardinality 168.
-/
theorem source_state_cardinality :
    Fintype.card KTMonad.Monad =
      168 := by

  exact
    KTMonad.card_monad

/--
The two defined source-state coordinate flips are involutions.
-/
theorem source_state_coordinate_flips_involutive :
    Function.Involutive
        GlyphStateDynamics.reverseStateTemporal
      ∧
    Function.Involutive
        GlyphStateDynamics.exchangeStatePhase := by

  exact
    ⟨
      GlyphStateDynamics.reverseStateTemporal_involutive,
      GlyphStateDynamics.exchangeStatePhase_involutive
    ⟩

/-
## Collected record properties
-/

/--
Collected properties of the explicitly defined source states, role labels,
dimension signatures and token records. Magnitudes remain supplied inputs.
-/
theorem token_record_and_signature_properties :
    Fintype.card KTMonad.Monad =
        168
      ∧
    Function.Involutive
        GlyphStateDynamics.reverseStateTemporal
      ∧
    Function.Involutive
        GlyphStateDynamics.exchangeStatePhase
      ∧
    Fintype.card Role =
        4
      ∧
    (
      expectedSignature .reducedAction =
          actionSignature
        ∧
      expectedSignature .causalConversion =
          causalSignature
        ∧
      expectedSignature .gravitationalCoupling =
          gravitySignature
        ∧
      expectedSignature .interactionStrength =
          dimensionlessSignature
    )
      ∧
    (
      ∀
        (source : KTMonad.Monad)
        (role : Role)
        (magnitude : ℝ)
        (hPositive :
          0 < magnitude),
        (
          mint
            source
            role
            magnitude
            hPositive
        ).source =
          source
          ∧
        (
          mint
            source
            role
            magnitude
            hPositive
        ).signature =
          expectedSignature role
    ) := by

  refine
    ⟨
      source_state_cardinality,
      GlyphStateDynamics.reverseStateTemporal_involutive,
      GlyphStateDynamics.exchangeStatePhase_involutive,
      role_card,
      ?_,
      ?_
    ⟩

  · exact
      ⟨
        rfl,
        rfl,
        rfl,
        rfl
      ⟩

  · intro source role magnitude hPositive

    exact
      ⟨
        mint_source
          source
          role
          magnitude
          hPositive,
        mint_signature
          source
          role
          magnitude
          hPositive
      ⟩

end PhysicalTokenInterface

#check PhysicalTokenInterface.Signature
#check PhysicalTokenInterface.actionSignature
#check PhysicalTokenInterface.causalSignature
#check PhysicalTokenInterface.gravitySignature
#check PhysicalTokenInterface.Role
#check PhysicalTokenInterface.expectedSignature
#check PhysicalTokenInterface.Token
#check PhysicalTokenInterface.Token.signature
#check PhysicalTokenInterface.mint
#check PhysicalTokenInterface.IsHbarToken
#check PhysicalTokenInterface.IsCausalToken
#check PhysicalTokenInterface.IsGravityToken
#check PhysicalTokenInterface.IsAlphaToken
#check PhysicalTokenInterface.alphaToken_is_dimensionless
#check PhysicalTokenInterface.Family
#check PhysicalTokenInterface.source_state_cardinality
#check PhysicalTokenInterface.token_record_and_signature_properties
