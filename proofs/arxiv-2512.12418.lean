-- Adapted from lefttosolve2/open-math-agents#95654 (Apache-2.0); modified.
import OMAStatements.S_arxiv_2512_12418

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_12418.main := by
  refine ⟨?_, ?_⟩
  · simp [OMA.S_arxiv_2512_12418.A, Matrix.det_fin_three]
  · intro x
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp [OMA.S_arxiv_2512_12418.A, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_two] at h0 h1 h2
      have hc : x 2 = 0 := by
        by_contra hne
        have hpos : 0 < x 2 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · nlinarith [sq_nonneg (x 1)]
          · exact hgt
        have hx1 : x 1 = x 2 ^ 2 - x 2 := by linarith
        have hle : x 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 2)]
        have hkey : x 2 * (x 2 - 1) ^ 2 = 1 := by
          have h3 : x 2 * (x 2 * (x 2 - 1) ^ 2 - 1) = 0 := by
            rw [hx1] at h1
            linarith
          rcases mul_eq_zero.mp h3 with h4 | h4
          · exact absurd h4 hne
          · linarith
        nlinarith [mul_pos hpos hpos, sq_nonneg (x 2 - 1)]
      have hb : x 1 = 0 := by
        rw [hc] at h1
        exact pow_eq_zero_iff (two_ne_zero) |>.mp h1
      have ha : x 0 * (x 0 - 1) = 0 := by
        rw [hb, hc] at h0
        linarith
      rcases mul_eq_zero.mp ha with h4 | h4
      · left
        funext i
        fin_cases i <;> simp [h4, hb, hc]
      · right
        have h5 : x 0 = 1 := by linarith
        funext i
        fin_cases i <;> simp [h5, hb, hc]
    · rintro (rfl | rfl) i <;> fin_cases i <;>
        simp [OMA.S_arxiv_2512_12418.A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
