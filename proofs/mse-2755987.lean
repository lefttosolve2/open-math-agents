import OMAStatements.S_mse_2755987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2755987.main := by
  intro l
  constructor
  · rintro ⟨v, hv, hAv⟩
    have h0 := congrFun hAv 0
    have h1 := congrFun hAv 1
    have h2 := congrFun hAv 2
    have h3 := congrFun hAv 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
    have hbc : (4 - l) * (v 1 - v 2) = 0 := by linear_combination h1 - h2
    have had : (2 - l) * (v 0 - v 3) = 0 := by linear_combination h0 - h3
    have hS : l * (v 0 + v 1 + v 2 + v 3) = 0 := by linear_combination -(h0 + h1 + h2 + h3)
    by_contra hne
    push_neg at hne
    obtain ⟨hl0, hl2, hl4⟩ := hne
    have hbc' : v 1 = v 2 := by
      rcases mul_eq_zero.1 hbc with h | h
      · exact absurd (by linarith : l = 4) hl4
      · linarith
    have had' : v 0 = v 3 := by
      rcases mul_eq_zero.1 had with h | h
      · exact absurd (by linarith : l = 2) hl2
      · linarith
    have hsum : v 0 + v 1 + v 2 + v 3 = 0 := (mul_eq_zero.1 hS).resolve_left hl0
    have ha : (4 - l) * v 0 = 0 := by linear_combination h0 + hsum + had'
    have e0 : v 0 = 0 := by
      rcases mul_eq_zero.1 ha with h | h
      · exact absurd (by linarith : l = 4) hl4
      · exact h
    have e3 : v 3 = 0 := by linarith
    have e1 : v 1 = 0 := by linarith
    have e2 : v 2 = 0 := by linarith
    apply hv
    rw [show v = ![v 0, v 1, v 2, v 3] by ext i; fin_cases i <;> rfl, e0, e1, e2, e3]
    ext i
    fin_cases i <;> rfl
  · rintro (rfl | rfl | rfl)
    · refine ⟨![1, 1, 1, 1], ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
    · refine ⟨![1, 0, 0, -1], ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
    · refine ⟨![0, 1, -1, 0], ?_, ?_⟩
      · intro h
        have := congrFun h 1
        simp at this
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
