import OMAStatements.S_mo_231933

open Filter OMA.S_mo_231933
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨by norm_num [charge], ?_, ?_⟩
  · intro m hm
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : (0 : ℝ) < m := by linarith
    have hden : 0 < (m : ℝ) * ((m : ℝ) + 1) := mul_pos hp (by linarith)
    have hsix : (6 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) - 2 by linarith)
        (show (0 : ℝ) ≤ (m : ℝ) + 3 by linarith)]
    have hstep : (m : ℝ) * ((m : ℝ) + 1) < ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) := by
      nlinarith
    have hlt := div_lt_div_of_pos_left (show (0 : ℝ) < 6 by norm_num) hden hstep
    have hle : (6 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 1 := (div_le_one hden).mpr hsix
    have hpos : (0 : ℝ) < 6 / ((m : ℝ) * ((m : ℝ) + 1)) := div_pos (by norm_num) hden
    simp only [charge, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hc : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hd := hc.atTop_mul_atTop₀ (tendsto_atTop_add_const_right atTop (1 : ℝ) hc)
    have hv := tendsto_inv_atTop_zero.comp hd
    change Tendsto (fun m : ℕ => 1 - 6 / ((m : ℝ) * ((m : ℝ) + 1))) atTop (𝓝 (1 : ℝ))
    simpa [div_eq_mul_inv] using (hv.const_mul (6 : ℝ)).const_sub (1 : ℝ)
