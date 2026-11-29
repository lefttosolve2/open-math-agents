import OMAStatements.S_mo_304087
import Mathlib

namespace OMA.S_mo_304087

theorem aux : ∀ n : ℕ, n ≤ 5 → ∀ x y z : ℚ, x + y = -1 →
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * gbinom x k ^ 2 * gbinom (y + z) (n - k) =
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * gbinom y k ^ 2 * gbinom (x + z) (n - k) := by
  intro n hn x y z h
  have hy : y = -1 - x := by linarith
  subst hy
  interval_cases n <;>
  simp [Finset.sum_range_succ, gbinom, descPochhammer_succ_right, Nat.factorial] <;>
  ring

end OMA.S_mo_304087

theorem OMA.solution : type_of% @OMA.S_mo_304087.main := OMA.S_mo_304087.aux
