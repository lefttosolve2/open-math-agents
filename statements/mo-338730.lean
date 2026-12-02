import Mathlib

/-!
# How many double-occurrence words have small disjoint-minor rank?

Source: https://mathoverflow.net/questions/338730/words-and-ranks (H. A. Helfgott, Problem 2).
Formalization: @PEIWEIWU-AYS.

Words are standardized by order of first appearance. This removes the n! choices of names.
Even the example in the question's comments has n! labelings. The positions in the word
remain distinguished. The coefficient matrix counts the two occurrences separately. Its
entries are integers and nonsingularity is over the rationals, equivalently nonzero integer
determinant. Row and column indices of a permitted minor are disjoint.

The source describes `relatively few` by comparison with C^n and (n!)^0.1, without specifying
quantifiers. We use an explicit two-parameter upper estimate. Fixed rank gives at most
exponentially many standardized words, and ranks o(n) give at most (n!)^o(1) words.
A uniform C^n cap at every rank o(n) would be false, as the permutation construction in
the companion proof shows. `Small w (2*r)` says exactly that every disjoint nonsingular
minor has order at most r.
-/

namespace OMA.S_mo_338730

/-- First and second occurrences, in order of first appearance. -/
abbrev Word (n : ℕ) :=
  {p : (Fin n → Fin (2*n)) × (Fin n → Fin (2*n)) //
    StrictMono p.1 ∧ (∀ i, p.1 i < p.2 i) ∧ Function.Bijective (Sum.elim p.1 p.2)}

/-- Number of occurrences of letter j strictly between the two occurrences of i. -/
def matrix {n : ℕ} (w : Word n) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  (if w.1.1 i < w.1.1 j ∧ w.1.1 j < w.1.2 i then 1 else 0) +
  (if w.1.1 i < w.1.2 j ∧ w.1.2 j < w.1.2 i then 1 else 0)

def Small {n : ℕ} (w : Word n) (m : ℕ) : Prop :=
  ∀ (r : ℕ) (I J : Fin r ↪ Fin n), (∀ a b, I a ≠ J b) →
    ((matrix w).submatrix I J).det ≠ 0 → 2*r ≤ m

/-- The number of standardized words of disjoint-minor rank at most `r`. -/
noncomputable def wordCount (n r : ℕ) : ℕ := Nat.card {w : Word n // Small w (2*r)}

theorem main : ∃ A B : ℕ, 0 < A ∧ 0 < B ∧
    ∀ n r : ℕ, wordCount n r ≤ A^n * (n+1)^(B*r) ∧
      (2*r ≤ n → (2*r).factorial ≤ wordCount n r) := by
  sorry

end OMA.S_mo_338730
