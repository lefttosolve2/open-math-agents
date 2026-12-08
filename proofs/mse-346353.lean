import OMAStatements.S_mse_346353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_346353.main := by
  constructor
  · intro hs
    have hev := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨k, hk⟩ := hev.exists
    have h3 : (3 : ℝ) ^ k ≤ 5 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h4 : (4 : ℝ) ^ k ≤ 5 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hp : (0 : ℝ) < 3 ^ k + 4 ^ k := by positivity
    rw [div_lt_iff₀ hp] at hk
    linarith
  · intro hs
    have key : ∀ n : ℕ, 1 / (n : ℝ) ≤ Real.tan (1 / (n : ℝ)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        simp
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hp : (0 : ℝ) < 1 / n := one_div_pos.mpr (by linarith)
        have hle : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]
          exact hn'
        have hpi := Real.pi_gt_three
        exact (Real.lt_tan hp (by linarith)).le
    exact Real.not_summable_one_div_natCast (Summable.of_nonneg_of_le (fun n => by positivity) key hs)
