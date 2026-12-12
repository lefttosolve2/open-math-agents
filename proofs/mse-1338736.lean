import OMAStatements.S_mse_1338736
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1338736.main := by
  intro A h1 hrec
  have key : ∀ n : ℕ, 1 ≤ n → 0 < A n ∧ 2 * (n : ℝ) - 1 ≤ A n ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ k hk ih =>
      obtain ⟨hp, hsq⟩ := ih
      rw [hrec k hk]
      have hi : 0 < 1 / A k := one_div_pos.2 hp
      refine ⟨by linarith, ?_⟩
      push_cast
      nlinarith [sq_nonneg (1 / A k), mul_one_div_cancel hp.ne']
  obtain ⟨hp, hsq⟩ := key 100 (by norm_num)
  norm_num at hsq
  nlinarith
