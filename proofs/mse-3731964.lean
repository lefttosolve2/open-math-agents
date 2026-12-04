import OMAStatements.S_mse_3731964
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3731964.main := by
  apply Filter.tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  intro n
  have hmem : (-(n : ℤ)) ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
  have h := Finset.single_le_sum (f := fun k : ℤ => ((1 : ℝ) / 2) ^ k) (fun k _ => by positivity) hmem
  have e : ((1 : ℝ) / 2) ^ (-(n : ℤ)) = 2 ^ n := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
  simp only [e] at h
  exact h
