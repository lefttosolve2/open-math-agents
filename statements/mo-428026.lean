import Mathlib

namespace OMA.S_mo_428026

/-!
MathOverflow 428026: A coincidence or a fact: determinants of two matrices
https://mathoverflow.net/questions/428026

Let `d_n` be the number of derangements (fixed-point-free permutations) of `n` elements.
The Hankel matrix of factorials `((i + j)!)_{0 ≤ i, j < n}` and the Hankel matrix of
derangement numbers `(d_{i + j})_{0 ≤ i, j < n}` have the exact same determinant for every `n`.
-/

def derangementCount (n : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i : Fin n, σ i ≠ i}

theorem main :
    ∀ n : ℕ,
      (Matrix.of fun i j : Fin n => (Nat.factorial (i.val + j.val) : ℤ)).det =
      (Matrix.of fun i j : Fin n => (derangementCount (i.val + j.val) : ℤ)).det := by
  sorry

end OMA.S_mo_428026
