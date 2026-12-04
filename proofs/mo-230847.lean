import OMAStatements.S_mo_230847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hdet : Matrix.det (OMA.S_mo_230847.Q z w)
      = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    simp only [OMA.S_mo_230847.Q, Matrix.det_fin_two_of]
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    ring
  refine ⟨hdet, fun h => ?_⟩
  rw [hdet]
  refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
  rcases h with h | h
  · have h1 := Complex.normSq_pos.mpr h
    have h2 := Complex.normSq_nonneg w
    linarith
  · have h1 := Complex.normSq_pos.mpr h
    have h2 := Complex.normSq_nonneg z
    linarith
