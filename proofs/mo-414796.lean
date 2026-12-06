import OMAStatements.S_mo_414796

private theorem lo_nat : (45126 : ℕ) ^ 177 < (23 ^ 5 : ℕ) ^ 121 := by decide
private theorem hi_nat : (23 ^ 5 : ℕ) ^ 175 < (45126 : ℕ) ^ 256 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hden_pos : (0 : ℝ) < Real.log 45126 := Real.log_pos (by norm_num)
    have hd_eq : (2 * 23 * 9 * 109 * 1 : ℝ) = 45126 := by norm_num
    rw [hd_eq, lt_div_iff₀ hden_pos]
    have hcast : (45126 : ℝ) ^ 177 < ((23 ^ 5 : ℕ) : ℝ) ^ 121 := by exact_mod_cast lo_nat
    have hlog := Real.log_lt_log (by positivity) hcast
    rw [Real.log_pow (45126 : ℝ) 177, Real.log_pow ((23 ^ 5 : ℕ) : ℝ) 121] at hlog
    push_cast at hlog
    have hpow : (6436343 : ℝ) = (23 : ℝ) ^ 5 := by norm_num
    have h45 : ((45126 : ℕ) : ℝ) = 45126 := by norm_num
    rw [hpow] at hlog
    calc (1.4628 : ℝ) * Real.log 45126
        < ((177 : ℝ) / 121) * Real.log 45126 :=
          mul_lt_mul_of_pos_right (by norm_num) hden_pos
      _ < Real.log ((23 : ℝ) ^ 5) := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num), mul_comm _ (121 : ℝ)]
          exact hlog
  · have hden_pos : (0 : ℝ) < Real.log 45126 := Real.log_pos (by norm_num)
    have hd_eq : (2 * 23 * 9 * 109 * 1 : ℝ) = 45126 := by norm_num
    rw [hd_eq, div_lt_iff₀ hden_pos]
    have hcast : ((23 ^ 5 : ℕ) : ℝ) ^ 175 < (45126 : ℝ) ^ 256 := by exact_mod_cast hi_nat
    have hlog := Real.log_lt_log (by positivity) hcast
    rw [Real.log_pow ((23 ^ 5 : ℕ) : ℝ) 175, Real.log_pow (45126 : ℝ) 256] at hlog
    push_cast at hlog
    have hpow : (6436343 : ℝ) = (23 : ℝ) ^ 5 := by norm_num
    rw [hpow] at hlog
    calc Real.log ((23 : ℝ) ^ 5)
        < ((256 : ℝ) / 175) * Real.log 45126 := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num), mul_comm _ (175 : ℝ)]
          exact hlog
      _ < (1.4629 : ℝ) * Real.log 45126 :=
          mul_lt_mul_of_pos_right (by norm_num) hden_pos
