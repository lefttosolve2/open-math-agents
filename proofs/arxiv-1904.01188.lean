import OMAStatements.S_arxiv_1904_01188

private lemma greenKernel_neg (x y z : ℝ) :
    OMA.S_arxiv_1904_01188.greenKernel (-x) y z = OMA.S_arxiv_1904_01188.greenKernel x y z := by
  simp only [OMA.S_arxiv_1904_01188.greenKernel, neg_mul, Real.sinh_neg]
  ring

private lemma greenKernel_of_le (κ y z : ℝ) (hκ : 0 < κ) (hyz : y ≤ z) :
    OMA.S_arxiv_1904_01188.greenKernel κ y z =
      (Real.exp κ * Real.exp (-κ * |y - z|) +
        Real.exp (-κ) * Real.exp (κ * |y - z|) -
        Real.exp κ * Real.exp (-κ * (y + z)) -
        Real.exp (-κ) * Real.exp (κ * (y + z))) /
        (4 * κ * Real.sinh κ) := by
  have hsinh : Real.sinh κ ≠ 0 := (Real.sinh_pos_iff.mpr hκ).ne'
  rw [OMA.S_arxiv_1904_01188.greenKernel, max_eq_right hyz, min_eq_left hyz,
    abs_of_nonpos (sub_nonpos.mpr hyz)]
  rw [Real.sinh_eq (κ * (1 - z)), Real.sinh_eq (κ * y)]
  have h1 : Real.exp (κ * (1 - z)) * Real.exp (κ * y) = Real.exp κ * Real.exp (-κ * -(y - z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(κ * (1 - z))) * Real.exp (-(κ * y)) = Real.exp (-κ) * Real.exp (κ * -(y - z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (κ * (1 - z)) * Real.exp (-(κ * y)) = Real.exp κ * Real.exp (-κ * (y + z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (-(κ * (1 - z))) * Real.exp (κ * y) = Real.exp (-κ) * Real.exp (κ * (y + z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hnum : (Real.exp (κ * (1 - z)) - Real.exp (-(κ * (1 - z)))) / 2 *
      ((Real.exp (κ * y) - Real.exp (-(κ * y))) / 2) =
      (Real.exp κ * Real.exp (-κ * -(y - z)) +
        Real.exp (-κ) * Real.exp (κ * -(y - z)) -
        Real.exp κ * Real.exp (-κ * (y + z)) -
        Real.exp (-κ) * Real.exp (κ * (y + z))) / 4 := by
    linear_combination (h1 + h2 - h3 - h4) / 4
  rw [hnum]
  field_simp [hκ.ne', hsinh]

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_01188.main := by
  intro k hk y z _ _
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hκ_pos : 0 < |(k : ℝ)| := abs_pos.mpr hk_ne
  have hgk_abs : OMA.S_arxiv_1904_01188.greenKernel (k : ℝ) y z =
      OMA.S_arxiv_1904_01188.greenKernel |(k : ℝ)| y z := by
    rcases le_or_gt (k : ℝ) 0 with hle | hgt
    · rw [abs_of_nonpos hle, greenKernel_neg]
    · rw [abs_of_pos hgt]
  rw [hgk_abs]
  rcases le_total y z with hyz | hzy
  · exact greenKernel_of_le |(k : ℝ)| y z hκ_pos hyz
  · have hcomm : OMA.S_arxiv_1904_01188.greenKernel |(k : ℝ)| y z =
        OMA.S_arxiv_1904_01188.greenKernel |(k : ℝ)| z y := by
      simp only [OMA.S_arxiv_1904_01188.greenKernel, max_comm, min_comm, mul_comm]
    rw [hcomm, greenKernel_of_le |(k : ℝ)| z y hκ_pos hzy, abs_sub_comm, add_comm z y]
