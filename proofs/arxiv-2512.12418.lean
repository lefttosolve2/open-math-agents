import OMAStatements.S_arxiv_2512_12418
import Mathlib

open OMA.S_arxiv_2512_12418 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_12418.main := by
  refine ⟨?_, ?_⟩
  · simp [A, Matrix.det_fin_three]
  · intro x
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
      by_cases hx1 : x 1 = 0
      · have hx2 : x 2 = 0 := by rw [hx1] at h1; linarith [h1]
        rw [hx1, hx2] at h0
        have : x 0 * (x 0 - 1) = 0 := by linarith [h0]
        rcases mul_eq_zero.mp this with h' | h'
        · left; funext i; fin_cases i <;> simp [h', hx1, hx2]
        · right; funext i; fin_cases i <;> simp [hx1, hx2] <;> linarith
      · exfalso
        have hc : x 1 ^ 3 = x 1 + 1 := by
          have h4 : x 1 ^ 4 = x 1 + x 1 ^ 2 := by
            have : x 2 = x 1 ^ 2 := by linarith [h1]
            rw [this] at h2; linarith [h2]
          have : x 1 * (x 1 ^ 3 - x 1 - 1) = 0 := by ring_nf; ring_nf at h4; linarith
          rcases mul_eq_zero.mp this with h' | h'
          · exact absurd h' hx1
          · linarith
        have hgt : 1 < x 1 := by
          by_contra hle
          push_neg at hle
          by_cases hneg : x 1 ≤ 0
          · nlinarith [sq_nonneg (x 1), sq_nonneg (x 1 + 1)]
          · push_neg at hneg
            nlinarith [mul_pos hneg hneg]
        have hx2 : x 2 = x 1 ^ 2 := by linarith [h1]
        nlinarith [sq_nonneg (x 0 - 1/2)]
    · rintro (rfl | rfl) <;> intro i <;> fin_cases i <;>
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
