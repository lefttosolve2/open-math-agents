import OMAStatements.S_mo_231933

namespace OMA.P_mo_231933

open OMA.S_mo_231933 Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨by norm_num [charge], fun m hm => ?_, ?_⟩
  · have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden1 : 0 < (m : ℝ) * ((m : ℝ) + 1) := by positivity
    have hden2 : 0 < ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [charge]
      have hle : 6 / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one hden1]
        nlinarith
      linarith
    · dsimp only [charge]
      have hlt : 6 / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) < 6 / ((m : ℝ) * ((m : ℝ) + 1)) := by
        apply div_lt_div_of_pos_left (by norm_num) hden1
        push_cast
        nlinarith
      linarith
    · dsimp only [charge]
      have hpos : 0 < 6 / ((m : ℝ) * ((m : ℝ) + 1)) := by positivity
      linarith
  · have hzero : Tendsto (fun m : ℕ => 6 / ((m : ℝ) * ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hbound : ∀ᶠ m : ℕ in atTop,
          ‖6 / ((m : ℝ) * ((m : ℝ) + 1))‖ ≤ 6 * ((m : ℝ) + 1)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [Real.norm_of_nonneg (by positivity)]
        rw [div_le_iff₀ (by positivity)]
        have hpos : 0 < (m : ℝ) + 1 := by positivity
        have heq : 6 * ((m : ℝ) + 1)⁻¹ * ((m : ℝ) * ((m : ℝ) + 1)) = 6 * (m : ℝ) := by
          field_simp [hpos.ne']
        linarith
      exact squeeze_zero_norm' hbound (by simpa using hinv.const_mul 6)
    change Tendsto (fun m : ℕ => (1 : ℝ) - 6 / ((m : ℝ) * ((m : ℝ) + 1))) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

end OMA.P_mo_231933

theorem OMA.solution : type_of% @OMA.S_mo_231933.main :=
  OMA.P_mo_231933.solution
