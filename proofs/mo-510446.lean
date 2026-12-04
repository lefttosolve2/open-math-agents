import OMAStatements.S_mo_510446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  rw [Matrix.mem_unitaryGroup_iff] at hU
  have h00 := congrFun (congrFun hU 0) 0
  have h01 := congrFun (congrFun hU 0) 1
  have h10 := congrFun (congrFun hU 1) 0
  have h11 := congrFun (congrFun hU 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.one_apply_eq,
    Complex.star_def] at h00 h01 h10 h11
  rw [Matrix.one_apply_ne (by decide)] at h01 h10
  by_cases hc : U 0 2 = 0 ∧ U 1 2 = 0
  · obtain ⟨hx0, hx1⟩ := hc
    rw [hx0] at h00 h01
    rw [hx1] at h10 h11
    refine ⟨![1, 0], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · funext i
      fin_cases i
      · simp [OMA.S_mo_510446.trunc, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.conjTranspose_apply]
        linear_combination h00
      · simp [OMA.S_mo_510446.trunc, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.conjTranspose_apply]
        linear_combination h10
  · refine ⟨![starRingEnd ℂ (U 1 2), -starRingEnd ℂ (U 0 2)], ?_, ?_⟩
    · intro h
      apply hc
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact ⟨h1, h0⟩
    · funext i
      fin_cases i
      · simp [OMA.S_mo_510446.trunc, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.conjTranspose_apply]
        linear_combination (starRingEnd ℂ (U 1 2)) * h00 - (starRingEnd ℂ (U 0 2)) * h01
      · simp [OMA.S_mo_510446.trunc, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.conjTranspose_apply]
        linear_combination (starRingEnd ℂ (U 1 2)) * h10 - (starRingEnd ℂ (U 0 2)) * h11
