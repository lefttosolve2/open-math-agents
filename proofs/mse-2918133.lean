import OMAStatements.S_mse_2918133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2918133.main := by
  refine ⟨?_, fun b hb => hb ⟨2, by norm_num, by norm_num⟩⟩
  rintro x ⟨n, hn, rfl⟩
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow]
    obtain ⟨k, hk⟩ := he
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · rw [ho.neg_one_pow]
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hneg : (-1 : ℝ) / n < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
    linarith
