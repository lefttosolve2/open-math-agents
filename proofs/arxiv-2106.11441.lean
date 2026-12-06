import OMAStatements.S_arxiv_2106_11441

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11441.main := by
  intro L _ _ G _ bracket _ skew jacobi i j x y hx hy hi hj
  have hij : (-1 : ℝ) ^ (i * j) = -1 := (hi.mul hj).neg_one_zpow
  have hii : (-1 : ℝ) ^ (i * i) = -1 := (hi.mul hi).neg_one_zpow
  have hji : (-1 : ℝ) ^ (j * i) = -1 := (hj.mul hi).neg_one_zpow
  have h_skew : bracket y x = bracket x y := by
    rw [skew j i y x hy hx, hji]
    simp
  have h_jac := jacobi i i j x x y hx hx hy
  rw [hij, hii, hji, h_skew] at h_jac
  simp only [neg_one_smul] at h_jac
  have h_eq : bracket (bracket x x) y = -(bracket (bracket x y) x + bracket (bracket x y) x) := by
    have h1 := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h_jac)
    rw [neg_add, neg_neg] at h1
    exact neg_eq_iff_eq_neg.mp h1
  rw [h_eq]
  rw [show (-2 : ℝ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul]
