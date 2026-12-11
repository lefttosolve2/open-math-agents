import OMAReductions.R_RationalDistanceProblem_rational_distance_problem_R1

namespace RationalDistH1

private lemma dist_eq_abs_rat {x y u v r : ℚ}
    (h : (x - u) ^ 2 + (y - v) ^ 2 = r ^ 2) :
    dist (!₂[(x : ℝ), (y : ℝ)] : EuclideanSpace ℝ (Fin 2)) !₂[(u : ℝ), (v : ℝ)] =
      ((|r| : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
  have hr : ((x : ℝ) - (u : ℝ)) ^ 2 + ((y : ℝ) - (v : ℝ)) ^ 2 = (r : ℝ) ^ 2 := by
    exact_mod_cast h
  rw [hr, Real.sqrt_sq_eq_abs]
  exact_mod_cast rfl

end RationalDistH1

theorem OMA.solution : OMA.R_RationalDistanceProblem_rational_distance_problem_R1.H1 := by
  intro x y a b c d ha hb hd hbf
  have hc : (x - 1) ^ 2 + (y - 1) ^ 2 = c ^ 2 := by linarith
  refine ⟨!₂[(x : ℝ), (y : ℝ)], ?_⟩
  intro i
  fin_cases i
  · change ¬ Irrational (dist (!₂[(x : ℝ), (y : ℝ)] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0])
    have h0 := RationalDistH1.dist_eq_abs_rat (u := 0) (v := 0) (by simpa using ha)
    simp only [Rat.cast_zero] at h0
    rw [h0]
    exact Rat.not_irrational |a|
  · change ¬ Irrational (dist (!₂[(x : ℝ), (y : ℝ)] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0])
    have h1 := RationalDistH1.dist_eq_abs_rat (u := 1) (v := 0) (by simpa using hb)
    simp only [Rat.cast_one, Rat.cast_zero] at h1
    rw [h1]
    exact Rat.not_irrational |b|
  · change ¬ Irrational (dist (!₂[(x : ℝ), (y : ℝ)] : EuclideanSpace ℝ (Fin 2)) !₂[1, 1])
    have h2 := RationalDistH1.dist_eq_abs_rat (u := 1) (v := 1) hc
    simp only [Rat.cast_one] at h2
    rw [h2]
    exact Rat.not_irrational |c|
  · change ¬ Irrational (dist (!₂[(x : ℝ), (y : ℝ)] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1])
    have h3 := RationalDistH1.dist_eq_abs_rat (u := 0) (v := 1) (by simpa using hd)
    simp only [Rat.cast_zero, Rat.cast_one] at h3
    rw [h3]
    exact Rat.not_irrational |d|
