import OMAStatements.S_mse_2998415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2998415.main := by
  intro x h1 hrec
  have inv : ∀ n, 1 ≤ n → 0 < x n ∧ 2 < x n ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ m hm ih =>
      obtain ⟨hp, hs⟩ := ih
      rw [hrec m hm]
      constructor
      · positivity
      · rw [div_pow, lt_div_iff₀ (by positivity)]
        nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hs)]
  intro n hn
  obtain ⟨hp, hs⟩ := inv n hn
  rw [hrec n hn, div_lt_iff₀ (by positivity)]
  nlinarith
