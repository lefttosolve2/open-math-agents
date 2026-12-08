import OMAStatements.S_mse_1043094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1043094.main := by
  have h0 : Filter.Tendsto (fun x : ℝ => x ^ 2) (nhds 0) (nhds 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    exact lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx0))
  have h3 : Filter.Tendsto (fun x : ℝ => (x ^ 2)⁻¹) (nhdsWithin 0 {0}ᶜ) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp h2
  have hg : Filter.Tendsto (fun x : ℝ => -((x ^ 2)⁻¹ / 2)) (nhdsWithin 0 {0}ᶜ) Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (h3.atTop_div_const (by norm_num))
  refine Filter.tendsto_atBot_mono' _ ?_ hg
  have h1 : ∀ᶠ x in nhds (0 : ℝ), x ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx hx0
  have hx0' : x ≠ 0 := hx0
  have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx0'))
  have hi : 0 < (x ^ 2)⁻¹ := inv_pos.mpr hx2
  have e : 1 / x - 1 / x ^ 2 = (x - 1) * (x ^ 2)⁻¹ := by
    first
    | (field_simp; done)
    | (field_simp; ring)
  have := mul_le_mul_of_nonneg_right (show x - 1 ≤ -1 / 2 by linarith [hx.2]) hi.le
  rw [e]
  linarith
