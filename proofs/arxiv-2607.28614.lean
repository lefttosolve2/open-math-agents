import OMAStatements.S_arxiv_2607_28614

open OMA.S_arxiv_2607_28614

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp _ ht hs x
  have hmu : t + s ≠ 0 := by linarith
  have hden : t + s - (2 * p - 1) * t ≠ 0 := by
    have h := mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ t by linarith)
    nlinarith
  have hfirst :
      (Matrix.mulVec (driftMatrix p t s) x + driftOffset l t s) 0 =
        ((2 * p - 1) * t / (t + s) - 1) * x 0 +
          (2 * l - 1) * t * s / (t + s) := by
    simp [driftMatrix, driftOffset, dotProduct, Fin.sum_univ_two]
  have hsecond :
      (Matrix.mulVec (driftMatrix p t s) x + driftOffset l t s) 1 =
        (2 * p - 1) * s / (t + s) * x 0 - x 1 +
          (2 * l - 1) * s ^ 2 / (t + s) := by
    simp [driftMatrix, driftOffset, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have hcoord (y : ℝ) :
      (2 * p - 1) * s / (t + s) * ((2 * l - 1) * t * s /
        (t + s - (2 * p - 1) * t)) - y + (2 * l - 1) * s ^ 2 / (t + s) =
      (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t) - y := by
    field_simp [hmu, hden]
    ring
  constructor
  · intro h
    have h0 : _ = (0 : ℝ) := congrFun h 0
    rw [hfirst] at h0
    field_simp [hmu] at h0
    have hx0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      apply (eq_div_iff hden).2
      linear_combination -h0
    have h1 : _ = (0 : ℝ) := congrFun h 1
    rw [hsecond, hx0, hcoord] at h1
    funext i
    fin_cases i
    · exact hx0
    · exact (sub_eq_zero.mp h1).symm
  · rintro rfl
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [hfirst]
      simp only [Matrix.cons_val_zero, Pi.zero_apply]
      field_simp [hmu, hden]
      ring
    · rw [hsecond]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      rw [hcoord, sub_self]
