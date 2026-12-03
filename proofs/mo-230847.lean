import OMAStatements.S_mo_230847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hd : Matrix.det (OMA.S_mo_230847.Q z w) = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    rw [OMA.S_mo_230847.Q, Matrix.det_fin_two_of]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    ring
  refine ⟨hd, fun h => ?_⟩
  rw [hd]
  norm_cast
  rcases h with h | h
  · have := Complex.normSq_pos.mpr h
    have := Complex.normSq_nonneg w
    linarith
  · have := Complex.normSq_pos.mpr h
    have := Complex.normSq_nonneg z
    linarith
