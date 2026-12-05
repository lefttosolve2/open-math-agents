import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Almost-spanning squares in permutations
Conjecture 4.2 of Dudek, Grytczuk and Ruciński, *Multiple twins in permutations*,
https://arxiv.org/abs/2107.06974. This is not their separate fixed-number
multiple-twins conjecture (Conjecture 4.1).
-/

namespace OMA.S_arxiv_2107_06974

/-- A square of size r is r pairwise disjoint length-r subsequences of
 the input permutation, all with the same relative order pattern.
 The single injection ensures that positions never repeat across subsequences. -/
def HasSquare {n : ℕ} (p : Equiv.Perm (Fin n)) (r : ℕ) : Prop :=
  ∃ pos : (Fin r × Fin r) ↪ Fin n,
    (∀ a i j : Fin r, i < j → pos (a,i) < pos (a,j)) ∧
    (∀ a b i j : Fin r,
      p (pos (a,i)) < p (pos (a,j)) ↔ p (pos (b,i)) < p (pos (b,j)))

theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ p : Equiv.Perm (Fin n),
      ∃ r : ℕ, HasSquare p r ∧ (n : ℝ) - (r : ℝ)^2 ≤ ε * n := by
  sorry

end OMA.S_arxiv_2107_06974
