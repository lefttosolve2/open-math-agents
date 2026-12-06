import Mathlib

/-!
# The sum of rational subspaces from their Plücker coordinates

MathOverflow 303291 asks for the Plücker coordinates of a sum when the input
subspaces may intersect. Coordinates are supplied as alternating arrays on
ordered row tuples. Entries for repeated indices are zero. Independent
nonzero scaling of the two input arrays is allowed. Having coordinates
proportional to the maximal minors of a full-column-rank matrix spanning
the subspace is the standard coordinate definition of its Plücker point.

For an input array p, index the columns of a matrix by a tuple I and a slot j.
Its entry in row i is p(I with slot j replaced by i). Concatenate the two
matrices built from the two inputs. Enumerate its nonzero minors and choose
one of largest order. Keep its column indices J. Evaluating determinants
in rows K and columns J, for every tuple K of that order, gives the output
coordinates. The theorem proves that there is always a choice and every
choice represents the sum, including for the zero subspace.

Milo Brandt's question: https://mathoverflow.net/questions/303291/
Related coordinate construction: Devriendt, Friedman, Reinke and Sturmfels,
The two lives of the Grassmannian, Remark 2.2 (the cocircuit matrix).
https://doi.org/10.1007/s44426-025-00007-x
Lean formalization by @jh005479-sudo using Mathlib.
-/

noncomputable section
namespace OMA.S_mo_303291

section
open Matrix Function Set Submodule
open scoped Matrix

abbrev Rows (n k : ℕ) := Fin k → Fin n

abbrev Coordinates (n k : ℕ) := Rows n k → ℚ

def minor {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (I : Rows n k) : ℚ :=
  (A.submatrix I id).det

def liftCols {n k : ℕ} (p : Coordinates n k) : Matrix (Fin n) (Rows n k × Fin k) ℚ :=
  fun i c => p (update c.1 c.2 i)

end

section
open Matrix Function Set Submodule
open scoped Matrix

def Represents {n k : ℕ} (p : Coordinates n k) (U : Submodule ℚ (Fin n → ℚ)) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin k) ℚ) (c : ℚ), c ≠ 0 ∧
    p = c • minor A ∧ (∃ I, minor A I ≠ 0) ∧ LinearMap.range A.mulVecLin = U

def joined {n k l : ℕ} (p : Coordinates n k) (q : Coordinates n l) :=
  Matrix.fromCols (liftCols p) (liftCols q)

end

section
open Matrix Function Set Submodule Module
open scoped Matrix

def output {n k l r : ℕ} (p : Coordinates n k) (q : Coordinates n l)
    (J : Fin r → (Rows n k × Fin k) ⊕ (Rows n l × Fin l)) : Coordinates n r :=
  fun I => ((joined p q).submatrix I J).det

end

section
open Matrix Function Set Submodule Module
open scoped Matrix

abbrev ScanIndex (n : ℕ) (L : Type) :=
  (r : Fin (n+1)) × (Rows n r.val × (Fin r.val → L))

def nonzeroMinors {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (A : Matrix (Fin n) L ℚ) : Finset (ScanIndex n L) :=
  Finset.univ.filter fun u => (A.submatrix u.2.1 u.2.2).det ≠ 0

def pivots {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (A : Matrix (Fin n) L ℚ) : Finset (ScanIndex n L) :=
  (nonzeroMinors A).filter fun u => u.1.val = (nonzeroMinors A).sup (fun z => z.1.val)

end

open Matrix Function Set Submodule Module
open scoped Matrix

theorem main :
    ∀ (n k l : ℕ) (p : Coordinates n k) (q : Coordinates n l) (U V : Submodule ℚ (Fin n → ℚ)),
      Represents p U → Represents q V →
      (pivots (joined p q)).Nonempty ∧
      ∀ u ∈ pivots (joined p q), Represents (output p q u.2.2) (U ⊔ V) := by
  sorry

end OMA.S_mo_303291
