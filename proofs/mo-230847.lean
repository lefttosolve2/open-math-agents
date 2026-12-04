import OMAStatements.S_mo_230847
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have h : Matrix.det (OMA.S_mo_230847.Q z w) = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    rw [OMA.S_mo_230847.Q, Matrix.det_fin_two_of, Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
    ring
  refine ⟨h, fun hz => ?_⟩
  rw [h, Ne, Complex.ofReal_eq_zero]
  intro e
  rcases hz with hz | hz
  · have := Complex.normSq_pos.2 hz
    have := Complex.normSq_nonneg w
    linarith
  · have := Complex.normSq_pos.2 hz
    have := Complex.normSq_nonneg z
    linarith
