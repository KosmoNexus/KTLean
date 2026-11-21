
import Mathlib.Tactic

namespace Riemann

/--
Every odd natural number belongs to exactly one
of the four odd residue classes modulo eight.
-/
theorem odd_mod_eight (n : ℕ) (hn : Odd n) :
    n % 8 = 1 ∨
    n % 8 = 3 ∨
    n % 8 = 5 ∨
    n % 8 = 7 := by
  obtain ⟨k, hk⟩ := hn
  omega

end Riemann

#print axioms Riemann.odd_mod_eight
