import OMAStatements.S_mse_300243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_300243.main := by
  intro hs
  have hb : ∀ n : ℕ, 1 / (2 * (n : ℝ)) ≤ 1 / ((n : ℝ) * (n : ℝ) ^ (1 / (n : ℝ))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 : (n : ℝ) ≤ 2 ^ n := by
        first
        | exact_mod_cast (Nat.lt_two_pow_self).le
        | exact_mod_cast (Nat.lt_two_pow_self n).le
        | exact_mod_cast (Nat.lt_two_pow n).le
      have h2 : (n : ℝ) ^ (1 / (n : ℝ)) ≤ 2 := by
        calc (n : ℝ) ^ (1 / (n : ℝ)) ≤ ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow hn'.le h1 (by positivity)
          _ = 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hn'.ne', Real.rpow_one]
      have h3 : 0 < (n : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hn' _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h2 hn'.le]
  have h4 : Summable (fun n : ℕ => 1 / (2 * (n : ℝ))) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hb hs
  have h5 : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
    refine (h4.mul_left 2).congr (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      first
      | (field_simp; done)
      | (field_simp; ring)
  exact Real.not_summable_one_div_natCast h5
