import OMAStatements.S_mse_3070005
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3070005.main := by
  intro P hodd
  have hpos : 0 < P.natDegree := hodd.pos
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hpos
  have key : ∀ Q : Polynomial ℝ, 0 < Q.natDegree → Q.leadingCoeff < 0 → ∃ x : ℝ, Q.eval x < 0 := by
    intro Q hQ hc
    have h := Polynomial.tendsto_atBot_of_leadingCoeff_nonpos Q
      (Polynomial.natDegree_pos_iff_degree_pos.mp hQ) hc.le
    exact (h.eventually (Filter.eventually_lt_atBot 0)).exists
  rcases lt_or_gt_of_ne (Polynomial.leadingCoeff_ne_zero.mpr hP0) with hc | hc
  · exact key P hpos hc
  · have hdeg : (P.comp (-Polynomial.X)).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_comp]
      simp
    have hlc : (P.comp (-Polynomial.X)).leadingCoeff = -P.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by simp)]
      simp [hodd.neg_one_pow]
    obtain ⟨x, hx⟩ := key (P.comp (-Polynomial.X)) (by rw [hdeg]; exact hpos) (by rw [hlc]; linarith)
    refine ⟨-x, ?_⟩
    rw [Polynomial.eval_comp] at hx
    simpa using hx
