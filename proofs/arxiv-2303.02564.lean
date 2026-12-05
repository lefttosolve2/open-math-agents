import OMAStatements.S_arxiv_2303_02564

open Real OMA.S_arxiv_2303_02564

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564.main := by
  intro β α hβ hα
  have ha := hα.1
  have hg : 0 < grading := by norm_num [grading]
  refine ⟨grading/β*((3:ℝ)^α/α),by positivity,?_⟩
  intro N ε hN _ hε hεN _ _
  have hN' : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  have hNi : 0 < (N:ℝ)⁻¹ := inv_pos.mpr hNp
  have hNi1 : (N:ℝ)⁻¹ ≤ 1 := by
    rw [inv_eq_one_div,div_le_iff₀ hNp,one_mul]
    linarith
  have hε1 := hεN.trans hNi1
  let b := ε+2*(1-ε)*(N:ℝ)⁻¹
  have hb : 0 < b :=
    add_pos_of_pos_of_nonneg hε (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hε1)) hNi.le)
  have hb3 : b ≤ 3*(N:ℝ)⁻¹ := by
    have hh := mul_nonneg hε.le hNi.le
    dsimp [b]
    linarith [show 2*(1-ε)*(N:ℝ)⁻¹ ≤ 2*(N:ℝ)⁻¹ by nlinarith only [hh]]
  have he : xLayer ε β (1/2)-xLayer ε β (1/2-(N:ℝ)⁻¹) =
      (grading*ε/β)*log (b/ε) := by
    unfold xLayer
    rw [show (1:ℝ)-2*(1-ε)*(1/2)=ε by ring,
      show (1:ℝ)-2*(1-ε)*(1/2-(N:ℝ)⁻¹)=b by dsimp [b]; ring,
      log_div hb.ne' hε.ne']
    ring
  rw [he]
  calc
    _ ≤ (grading*ε/β)*log (3*(N:ℝ)⁻¹/ε) :=
      mul_le_mul_of_nonneg_left (log_le_log (div_pos hb hε) (div_le_div_of_nonneg_right hb3 hε.le)) (by positivity)
    _ ≤ (grading*ε/β)*((3*(N:ℝ)⁻¹/ε)^α/α) :=
      mul_le_mul_of_nonneg_left (log_le_rpow_div (by positivity) ha) (by positivity)
    _ = _ := by
      rw [Real.div_rpow (by positivity) hε.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hNi.le,
        Real.inv_rpow hNp.le,Real.rpow_sub hε,Real.rpow_one,Real.rpow_neg hNp.le]
      ring
