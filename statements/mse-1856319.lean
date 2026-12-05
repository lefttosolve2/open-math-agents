import Mathlib

/-!
# ⋃ A_n = ⋃ B_n where B_n = A_n minus the earlier A_i

The question asks to prove `⋃_{n≥1} A_n = ⋃_{n≥1} B_n` where `B_1 = A_1` and `B_n = A_n - ⋃_{i=1}^{n-1} A_i` for `n ≥ 2`.
Formalized here for sequences of sets `A, B : ℕ → Set α`, indexed from `1`.

Source: https://math.stackexchange.com/questions/1856319
-/

namespace OMA.S_mse_1856319

theorem main : ∀ (α : Type) (A B : ℕ → Set α), B 1 = A 1 → (∀ n, 2 ≤ n → B n = A n \ ⋃ i ∈ Finset.Icc 1 (n - 1), A i) → (⋃ n ∈ Set.Ici 1, A n) = ⋃ n ∈ Set.Ici 1, B n := by
  sorry

end OMA.S_mse_1856319
