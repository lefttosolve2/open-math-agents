import OMAStatements.S_mo_376481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376481.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (h 0 1 0 1 (by norm_num) (by norm_num)
      ((MvPolynomial.X 0 - MvPolynomial.C (1/2)) ^ 2)).1 (by
        intro x y _ _ _ _
        simp only [map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        positivity)
    obtain ⟨S, co, hco, heq⟩ := h1
    have e1 := heq (1/2) (1/2)
    have e2 := heq 0 0
    simp only [map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero] at e1 e2
    have hz : ∀ e ∈ S, co e * ((1:ℝ)/2 - 0) ^ e.1 * (1 - 1/2) ^ e.2.1 * (1/2 - 0) ^ e.2.2.1
        * (1 - 1/2) ^ e.2.2.2 = 0 := by
      have hnn : ∀ e ∈ S, 0 ≤ co e * ((1:ℝ)/2 - 0) ^ e.1 * (1 - 1/2) ^ e.2.1 * (1/2 - 0) ^ e.2.2.1
        * (1 - 1/2) ^ e.2.2.2 := by
        intro e he
        have := hco e he
        positivity
      refine (Finset.sum_eq_zero_iff_of_nonneg hnn).1 ?_
      rw [← e1]; norm_num
    have hc : ∀ e ∈ S, co e = 0 := by
      intro e he
      have := hz e he
      have h2 : ((1:ℝ)/2 - 0) ^ e.1 * (1 - 1/2) ^ e.2.1 * (1/2 - 0) ^ e.2.2.1
        * (1 - 1/2) ^ e.2.2.2 ≠ 0 := by positivity
      have h4 : co e * (((1:ℝ)/2 - 0) ^ e.1 * (1 - 1/2) ^ e.2.1 * (1/2 - 0) ^ e.2.2.1
        * (1 - 1/2) ^ e.2.2.2) = 0 := by linarith
      exact (mul_eq_zero.1 h4).resolve_right h2
    rw [Finset.sum_eq_zero (fun e he => by rw [hc e he]; ring)] at e2
    norm_num at e2
  · have h1 := (h 0 1 0 1 (by norm_num) (by norm_num) 0).2
      ⟨∅, fun _ => 0, by simp, by simp⟩ 0 0 le_rfl zero_le_one le_rfl zero_le_one
    simp at h1
