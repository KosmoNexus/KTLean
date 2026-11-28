import KTLean.Riemann.LoomFanoSpectralTest33
import KTLean.PascalMod3

/-!
# Riemann Module 34 — Pascal-Indexed Fano Spectral Growth

Reverse-geometry test, NOT a proof of RH.

The Fano operator in Module 33 is an involution: its eigenvalues are
restricted to ±1. The existing Pascal rows have `n+1` entries at row `n`.
Here we examine the simplest row-length-weighted combination of these
actual existing structures on amplitudes indexed by Nat × Fano.Point.

Crucial distinction: choosing row length as the operator's weight is a
NEW MODELING CHOICE. The weight is not forced by the Fano involution,
by Pascal control propagation, or by Tkairos. The theorems below are
conditional consequences of that explicit choice, not evidence of a
canonical operator with zeta spectral ordinates.

The test establishes:
* an infinite-dimensional carrier (unbounded Pascal row index);
* a row-local operator built from Fano reflection and Pascal row length;
* exact row eigenvalues ±(n+1) for nonzero row eigenvectors;
* actual + (n+1) eigenvectors and arbitrarily large eigenvalues;
* absence of eigenvalues at nonreal spectral parameters in each row.

It does NOT construct an analytic determinant, the completed xi function,
or a zero-preserving correspondence with the Riemann zeta function.
-/

namespace KTLean.Riemann
namespace LoomInfiniteSpectralTest34

open LoomFanoSpectralTest33

/-- An unbounded natural row address, coupled to an actual Fano point. -/
abbrev LoomSpectralAddress := Nat × Fano.Point

/-- Complex amplitudes on the infinite set of Pascal-indexed Fano states. -/
abbrev LoomAmplitude := LoomSpectralAddress → ℂ

/-- The row length is computed from the existing Pascal control field. -/
def rowWeightNat (n : Nat) : Nat := (PascalMod3.row n).length

/-- Its complex scalar embedding. -/
def rowWeight (n : Nat) : ℂ := (rowWeightNat n : ℂ)

@[simp] theorem rowWeightNat_eq (n : Nat) : rowWeightNat n = n + 1 := by
  exact PascalMod3.row_length n

@[simp] theorem rowWeight_eq (n : Nat) : rowWeight n = (n + 1 : Nat) := by
  simp [rowWeight, rowWeightNat_eq]

/-- Rowwise scaling of the same Fano reflection used in Module 33. -/
def rowOperator (anchor : Fano.Point) (n : Nat)
    (v : Fano.Point → ℂ) : Fano.Point → ℂ :=
  fun p => rowWeight n * v (reflectPoint anchor p)

/-- The operator acts on the full infinite Pascal-Fano carrier. -/
def infiniteOperator (anchor : Fano.Point)
    (v : LoomAmplitude) : LoomAmplitude :=
  fun address =>
    rowWeight address.1 * v (address.1, reflectPoint anchor address.2)

/-- Each row is invariant: the operator does not mix row indices. -/
theorem infiniteOperator_row (anchor : Fano.Point)
    (v : LoomAmplitude) (n : Nat) (p : Fano.Point) :
    infiniteOperator anchor v (n, p) =
      rowOperator anchor n (fun q => v (n, q)) p := by
  rfl

/-- The square is multiplication by the square of the Pascal row length. -/
theorem rowOperator_square (anchor : Fano.Point) (n : Nat)
    (v : Fano.Point → ℂ) :
    rowOperator anchor n (rowOperator anchor n v) =
      (fun p => rowWeight n * rowWeight n * v p) := by
  funext p
  change rowWeight n * (rowWeight n *
    v (reflectPoint anchor (reflectPoint anchor p))) =
    rowWeight n * rowWeight n * v p
  rw [reflectPoint_involutive anchor p]
  ring

/-- An eigenvalue at a given Pascal row, witnessed by a nonzero vector. -/
def HasRowEigenvector (anchor : Fano.Point) (n : Nat)
    (lambda : ℂ) : Prop :=
  ∃ v : Fano.Point → ℂ,
    (∃ p : Fano.Point, v p ≠ 0) ∧
    ∀ p : Fano.Point,
      rowOperator anchor n v p = lambda * v p

/-- Any row eigenvalue squares to the square of its intrinsic row weight. -/
theorem row_eigenvalue_square (anchor : Fano.Point) (n : Nat)
    (lambda : ℂ) (h : HasRowEigenvector anchor n lambda) :
    lambda * lambda = rowWeight n * rowWeight n := by
  rcases h with ⟨v, ⟨p, hp⟩, heig⟩
  have hfirst := heig p
  have hsecond := heig (reflectPoint anchor p)
  have hdouble :
      rowOperator anchor n (rowOperator anchor n v) p =
        lambda * (lambda * v p) := by
    change rowWeight n * (rowOperator anchor n v (reflectPoint anchor p)) =
      lambda * (lambda * v p)
    rw [hsecond]

    have hw : rowWeight n * v (reflectPoint anchor p) =
        lambda * v p := hfirst
    calc
      rowWeight n * (lambda * v (reflectPoint anchor p)) =
          lambda * (rowWeight n * v (reflectPoint anchor p)) := by ring
      _ = lambda * (lambda * v p) := by rw [hw]
  have hsq : (rowWeight n * rowWeight n) * v p =
      (lambda * lambda) * v p := by
    calc
      (rowWeight n * rowWeight n) * v p =
          rowOperator anchor n (rowOperator anchor n v) p := by
            rw [rowOperator_square]
      _ = lambda * (lambda * v p) := hdouble
      _ = (lambda * lambda) * v p := by ring
  have hzero : (lambda * lambda - rowWeight n * rowWeight n) * v p = 0 := by
    calc
      (lambda * lambda - rowWeight n * rowWeight n) * v p =
        (lambda * lambda) * v p -
        (rowWeight n * rowWeight n) * v p := by ring
      _ = 0 := by rw [hsq]; ring
  have heq : lambda * lambda - rowWeight n * rowWeight n = 0 :=
    (mul_eq_zero.mp hzero).resolve_right hp
  exact sub_eq_zero.mp heq

/-- A row eigenvalue must be one of two REAL signed row lengths. -/
theorem row_eigenvalue_signed (anchor : Fano.Point) (n : Nat)
    (lambda : ℂ) (h : HasRowEigenvector anchor n lambda) :
    lambda = rowWeight n ∨ lambda = -rowWeight n := by
  have hs := row_eigenvalue_square anchor n lambda h
  have hf : (lambda - rowWeight n) * (lambda + rowWeight n) = 0 := by
    calc
      (lambda - rowWeight n) * (lambda + rowWeight n) =
          lambda * lambda - rowWeight n * rowWeight n := by ring
      _ = 0 := by rw [hs]; ring
  rcases mul_eq_zero.mp hf with hp | hn
  · exact Or.inl (sub_eq_zero.mp hp)
  · right
    calc
      lambda = lambda + rowWeight n - rowWeight n := by ring
      _ = -rowWeight n := by rw [hn]; ring

/-- Every row has an actual positive-weight eigenvector: the constant 1. -/
theorem positive_row_eigenvalue (anchor : Fano.Point) (n : Nat) :
    HasRowEigenvector anchor n (rowWeight n) := by
  refine ⟨(fun _ => (1 : ℂ)), ⟨anchor, by norm_num⟩, ?_⟩
  intro p
  simp [rowOperator]

/-- Pascal row lengths are unbounded and each supplies a genuine eigenvalue. -/
theorem unbounded_positive_spectrum (anchor : Fano.Point) (bound : Nat) :
    ∃ n : Nat,
      bound < rowWeightNat n ∧
      HasRowEigenvector anchor n (rowWeight n) := by
  refine ⟨bound, ?_, positive_row_eigenvalue anchor bound⟩
  simp [rowWeightNat_eq]

/-- All row eigenvalues have vanishing imaginary component. -/
theorem row_eigenvalue_im_zero (anchor : Fano.Point) (n : Nat)
    (lambda : ℂ) (h : HasRowEigenvector anchor n lambda) :
    lambda.im = 0 := by
  rcases row_eigenvalue_signed anchor n lambda h with hp | hn
  · rw [hp]
    simp [rowWeight]
  · rw [hn]
    simp [rowWeight]

/-!
## Reverse-bridge verdict

The existing Pascal row index can support a countably infinite carrier.
The weighted Fano involution constructed HERE has unbounded REAL row
spectra. But we chose the weight `(PascalMod3.row n).length = n+1`.
That choice is not a theorem of KT and produces only integer-spaced
spectral magnitudes. No xi/zeta correspondence has been established.

The next useful test must determine whether a coupling of propagation,
Fano completion and Tkairos SELECTS a canonical operator and whether
its spectral counting has the properties required of actual zeta zeros.
-/

end LoomInfiniteSpectralTest34
end KTLean.Riemann

#print axioms KTLean.Riemann.LoomInfiniteSpectralTest34.rowWeightNat_eq
#print axioms KTLean.Riemann.LoomInfiniteSpectralTest34.rowWeight_eq
#print axioms KTLean.Riemann.LoomInfiniteSpectralTest34.infiniteOperator_row
#print axioms KTLean.Riemann.LoomInfiniteSpectralTest34.rowOperator_square
#print axioms KTLean.Riemann.LoomInfiniteSpectralTest34.row_eigenvalue_square
#print axioms KTLean.Riemann.LoomInfiniteSpectralTest34.row_eigenvalue_signed
#print axioms KTLean.Riemann.LoomInfiniteSpectralTest34.positive_row_eigenvalue
#print axioms KTLean.Riemann.LoomInfiniteSpectralTest34.unbounded_positive_spectrum
#print axioms KTLean.Riemann.LoomInfiniteSpectralTest34.row_eigenvalue_im_zero
