import KTLean.OctonionUnitTriples
import KTLean.SevenForcingFanoEquivalence

/-!
# The imaginary octonion units are the Fano plane

Verified with Lean 4.31.0. The frozen statements are unchanged.

Two routes to the same conclusion.

* Explicit: a stated relabeling carries `third` to `Fano.complete`.
* Abstract: the SevenForcing theorem already says any nondegenerate
  seven-point triple system is the Fano plane; apply it.

-/

namespace OctonionFanoBridge

/--
The relabeling. Imaginary unit `i` (that is, `unit i.succ`) goes to this
Fano point. Found by search outside Lean; 168 relabelings work and this is
one of them. The identity relabeling does not work.
-/
def toFano : Fin 7 → Fano.Point :=
  ![0, 1, 3, 2, 6, 4, 5]

theorem toFano_injective : Function.Injective toFano := by
  decide

theorem toFano_surjective : Function.Surjective toFano := by
  decide

/--
FROZEN STATEMENT 9.
The relabeling carries the octonion "third unit" operation to the Fano
completion operation.
-/
theorem toFano_third :
    ∀ a b : Fin 7,
      toFano (OctonionUnitTriples.third a b) =
        Fano.complete (toFano a) (toFano b) := by
  decide

/--
FROZEN STATEMENT 10.
The same conclusion with no relabeling chosen by hand, from the existing
SevenForcing identification theorem.
-/
theorem imaginary_units_are_fano :
    ∃ equivalence : Fin 7 ≃ Fano.Point,
      ∀ a b : Fin 7,
        equivalence (OctonionUnitTriples.tripleSystem.complete a b) =
          Fano.system.complete (equivalence a) (equivalence b) :=
  SevenForcingFanoEquivalence.seven_point_nondegenerate_is_fano
    OctonionUnitTriples.tripleSystem
    OctonionUnitTriples.tripleSystem_nondegenerate
    OctonionUnitTriples.card_imaginary_units

end OctonionFanoBridge
