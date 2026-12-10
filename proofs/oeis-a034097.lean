import OMAStatements.S_oeis_a034097
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_oeis_a034097.main := fun n h => by
  let k := n.sqrt; let lo := k ^ 2 + k / 5 + 1; let hi := k ^ 2 + 2 * k / 5
  have lr c j : 10 * k + c ≤ (100 * j).sqrt ↔ 100 * k ^ 2 + 20 * k * c + c ^ 2 ≤ 100 * j := by
    rw [Nat.le_sqrt', show (10 * k + c) ^ 2 = 100 * k ^ 2 + 20 * k * c + c ^ 2 by ring]
  have rl c j : (100 * j).sqrt < 10 * k + c ↔ 100 * j < 100 * k ^ 2 + 20 * k * c + c ^ 2 := by
    rw [← Nat.not_le, lr, Nat.not_le]
  have hk : k ^ 2 ≤ n := Nat.sqrt_le' n
  have hk' : n < (k + 1) ^ 2 := Nat.lt_succ_sqrt' n
  rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring] at hk'
  have hn : (100 * n).sqrt = 10 * k + 1 := by have := (lr 0 n).2 (by omega); have := (rl 10 n).2 (by omega); omega
  have hlo := (lr 1 n).1 (by omega); have hhi := (rl 2 n).1 (by omega)
  refine ⟨lo, hi, by omega, by omega, by omega, fun j _ _ => ?_, ?_, ?_, ?_⟩
  · have := (lr 1 j).2 (by omega); have := (rl 2 j).2 (by omega); omega
  · have := (lr 0 (lo - 1)).2 (by omega); have := (rl 1 (lo - 1)).2 (by omega); omega
  · have := (lr 2 (hi + 1)).2 (by omega); have := (rl 11 (hi + 1)).2 (by omega); omega
  · have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr <;> omega
