import OMAStatements.S_mse_4265952


open OMA.S_mse_4265952

private def pt (x y : ℝ) : Point2 := WithLp.toLp 2 ![x, y]

private def P : Fin 5 → Point2 :=
  ![pt 6 0, pt (-1) 4, pt (-2) 1, pt (-2) (-1), pt (-1) (-4)]

private theorem ds (u v : Point2) :
    dist u v ^ 2 = (u 0 - v 0)^2 + (u 1 - v 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem dp (x y a b : ℝ) :
    dist (pt x y) (pt a b) = Real.sqrt ((x-a)^2 + (y-b)^2) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := pt x y) (y := pt a b)), ds]
  rfl

private theorem nextP (i : Fin 5) : P (i + 1) =
    ![pt (-1) 4, pt (-2) 1, pt (-2) (-1), pt (-1) (-4), pt 6 0] i := by
  fin_cases i <;> rfl

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4265952.main) := by
  intro h
  have hc : IsConvexPentagon P := by
    left
    intro i j hij hj
    rw [nextP]
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact (hj rfl).elim
      | norm_num [P, pt, cross2]
  have hz : ∑ i, P i = 0 := by
    ext j
    fin_cases j <;> norm_num [Fin.sum_univ_succ, P, pt]
  have hm (i : Fin 5) : ‖P i‖ ≤ ‖P 0‖ := by
    have hs : ‖P i‖^2 ≤ ‖P 0‖^2 := by
      fin_cases i <;> norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, P, pt]
    nlinarith [norm_nonneg (P i), norm_nonneg (P 0)]
  have hu : Real.sqrt 65 < (81 : ℝ)/10 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 65 by norm_num), Real.sqrt_nonneg 65]
  have hl : (63 : ℝ)/20 < Real.sqrt 10 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num), Real.sqrt_nonneg 10]
  have hp : perimeter P = 2 * Real.sqrt 65 + 2 * Real.sqrt 10 + 2 := by
    unfold perimeter
    simp_rw [nextP]
    norm_num [Fin.sum_univ_succ, P, dp] <;> ring
  have hd (i j : Fin 5) : dist (P i) (P j) < perimeter P / 3 := by
    have hs : dist (P i) (P j)^2 ≤ 65 := by
      fin_cases i <;> fin_cases j <;> norm_num [ds, P, pt]
    have hb := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq dist_nonneg] at hb
    linarith
  have proj (x y : ℝ) : projOnto (pt 6 0) (pt x y) = pt x 0 := by
    have hn : ‖pt 6 0‖^2 = 36 := by
      norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, pt]
    unfold projOnto
    rw [hn]
    ext j
    fin_cases j <;> simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, pt] <;> ring
  have hh := h P 0 hc hz hd hm
  have hr : ∑ i, dist (P 0) (P i) = 4 * Real.sqrt 65 := by
    norm_num [Fin.sum_univ_succ, P, dp] <;> ring
  have h49 : Real.sqrt 49 = 7 := by norm_num
  have h64 : Real.sqrt 64 = 8 := by norm_num
  have he : ∑ i, dist (P 0) (projOnto (P 0) (P i)) = 30 := by
    norm_num [Fin.sum_univ_succ, P, proj, dp, h49, h64]
  rw [he, hr] at hh
  have hp' := Real.pi_gt_three
  have ht := Real.sin_gt_sub_cube (show (0 : ℝ) < 3/5 by norm_num)
  norm_num at ht
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (x := (3 : ℝ)/5) (y := Real.pi/5) (by linarith) (by linarith) (by linarith)
  have hb : 30 ≤ 4 * Real.sqrt 65 / (2 * Real.sin (Real.pi/5)) := by
    convert hh using 1 <;> ring
  have := (le_div_iff₀ (show 0 < 2 * Real.sin (Real.pi/5) by linarith)).mp hb
  linarith
