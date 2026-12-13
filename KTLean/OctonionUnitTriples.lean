import KTLean.OctonionUnits
import KTLean.SevenForcing

/-!
# The imaginary octonion units form a triple system

Verified with Lean 4.31.0. The frozen statements are unchanged.

Imaginary unit number `i : Fin 7` stands for `OctonionUnits.unit i.succ`.
For distinct `a` and `b`, `third a b` is the imaginary unit that their
product is plus or minus. On the diagonal, `third a a = a` supplies the
Steiner completion convention. The sign is ignored in this module on
purpose; it is the subject of `OctonionOrientation`.
-/

namespace OctonionUnitTriples

/-- The third imaginary unit determined by two; a unit with itself gives itself. -/
def third : Fin 7 → Fin 7 → Fin 7 :=
  ![
    ![0, 2, 1, 4, 3, 6, 5],
    ![2, 1, 0, 5, 6, 3, 4],
    ![1, 0, 2, 6, 5, 4, 3],
    ![4, 5, 6, 3, 0, 1, 2],
    ![3, 6, 5, 0, 4, 2, 1],
    ![6, 3, 4, 1, 2, 5, 0],
    ![5, 4, 3, 2, 1, 0, 6]
  ]

/--
FROZEN STATEMENT 6.
`third` is read off the unit multiplication table, not chosen separately.
-/
theorem third_is_product_index :
    ∀ a b : Fin 7, a ≠ b →
      OctonionUnits.prodIndex a.succ b.succ = (third a b).succ := by
  decide

theorem third_self : ∀ a : Fin 7, third a a = a := by
  decide

theorem third_comm : ∀ a b : Fin 7, third a b = third b a := by
  decide

theorem third_left : ∀ a b : Fin 7, third a (third a b) = b := by
  decide

/--
FROZEN STATEMENT 7.
The imaginary units with `third` are a triple system in the sense already
used by the SevenForcing branch.
-/
def tripleSystem : Steiner.TripleSystem (Fin 7) where
  complete := third
  complete_self := third_self
  complete_comm := third_comm
  complete_left := third_left

/--
FROZEN STATEMENT 8.
The system is nondegenerate: unit 3 is not on the block of units 0 and 1.
-/
theorem tripleSystem_nondegenerate :
    SevenForcing.Nondegenerate tripleSystem := by
  refine ⟨0, 1, 3, by decide, ?_⟩
  decide

theorem card_imaginary_units : Fintype.card (Fin 7) = 7 :=
  Fintype.card_fin 7

end OctonionUnitTriples
