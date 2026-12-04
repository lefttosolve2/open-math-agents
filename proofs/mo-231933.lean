import OMAStatements.S_mo_231933

open Filter OMA.S_mo_231933
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨by norm_num [charge], ?_, ?_⟩
  · intro m hm
    have hmReal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos : 0 < (m : ℝ) * ((m : ℝ) + 1) := by positivity
    have hdenom : (6 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by
      calc
        (6 : ℝ) = 2 * 3 := by norm_num
        _ ≤ _ := mul_le_mul hmReal (by linarith) (by norm_num) (by positivity)
    have hnext : (m : ℝ) * ((m : ℝ) + 1) <
        ((m : ℝ) + 1) * (((m : ℝ) + 1) + 1) := by
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · exact sub_nonneg.mpr ((div_le_one hpos).mpr hdenom)
    · simp only [charge, Nat.cast_add, Nat.cast_one]
      exact sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) hpos hnext) 1
    · exact sub_lt_self _ (div_pos (by norm_num) hpos)
  · have hdenom : Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1)) atTop atTop := by
      refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
      nlinarith [sq_nonneg (m : ℝ)]
    have hinv := tendsto_inv_atTop_zero.comp hdenom
    delta charge
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (6 : ℝ))).mul hinv)
