import OMAStatements.S_mse_3762594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3762594.main := by
  intro a h0 h1 hrec
  have pos : ∀ n, 1 ≤ a (n + 1) := by
    intro n
    cases n with
    | zero => rw [h1]; norm_num
    | succ m => rw [show m + 1 + 1 = m + 2 from rfl, hrec]; exact Nat.le_add_left 1 _
  have aux : ∀ n, a n + 1 ≤ 2 ^ (2 ^ (n + 1)) ∧ a (n + 1) + 1 ≤ 2 ^ (2 ^ (n + 1 + 1)) := by
    intro n
    induction n with
    | zero => rw [h0, h1]; norm_num
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      refine ⟨i2, ?_⟩
      have hA : (2:ℕ) ^ (2 ^ (n + 1 + 1)) = (2 ^ (2 ^ (n + 1))) ^ 2 := by rw [← pow_mul, ← pow_succ]
      have hA2 : (2:ℕ) ^ (2 ^ (n + 1 + 1 + 1)) = (2 ^ (2 ^ (n + 1 + 1))) ^ 2 := by rw [← pow_mul, ← pow_succ]
      rw [hA2, hA]
      rw [hA] at i2
      rw [show n + 1 + 1 = n + 2 from rfl, hrec n]
      have hp := pos n
      generalize (2:ℕ) ^ (2 ^ (n + 1)) = B at i1 i2 ⊢
      have hy : a n ^ 2 + 1 ≤ B ^ 2 := by nlinarith [Nat.mul_le_mul i1 i1]
      have hm := Nat.mul_le_mul i2 hy
      nlinarith [Nat.zero_le (a n ^ 2), Nat.zero_le (a (n + 1) * a n ^ 2)]
  intro n
  have := (aux n).1
  omega
