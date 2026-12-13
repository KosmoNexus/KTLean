import KTLean.OctonionFanoBridge

/-!
# Orientation carried by the octonion product

Verified with Lean 4.31.0. The frozen statements are unchanged.

The triple system forgets the sign of a product. This module records it.
It is deliberately small. Further statements about orientation should be
written down and frozen before anyone attempts to prove them.
-/

namespace OctonionOrientation

/-- Sign flag of the ordered product of imaginary units `a` and `b`. -/
def negative (a b : Fin 7) : Bool :=
  OctonionUnits.prodNeg a.succ b.succ

/--
FROZEN STATEMENT 11.
Reversing the order of two distinct imaginary units flips the sign.
-/
theorem reversal_flips_sign :
    ∀ a b : Fin 7, a ≠ b → negative a b ≠ negative b a := by
  decide

/--
FROZEN STATEMENT 12.
On each line the sign is cyclic: if a then b gives +c, then b then c gives
+a and c then a gives +b.
-/
theorem sign_is_cyclic_on_lines :
    ∀ a b : Fin 7, a ≠ b →
      negative a b = negative b (OctonionUnitTriples.third a b) ∧
      negative a b = negative (OctonionUnitTriples.third a b) a := by
  decide

/-
OPEN TARGET, NOT YET A THEOREM.

A search outside Lean found that none of the 168 relabelings onto the
repository's Fano table gives every line the sign + in the order
x, x+1, x+3. Before this is stated in Lean, decide what the claim should
be: about this cyclic order only, or about all consistent orientations of
the seven lines. Write the statement first.
-/

end OctonionOrientation
