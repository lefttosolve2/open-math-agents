import OMAStatements.S_mo_230847
import Mathlib

open OMA.S_mo_230847 in
theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hdet : Matrix.det (Q z w) = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    simp only [Q, Matrix.det_fin_two_of]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    ring
  refine ⟨hdet, fun h => ?_⟩
  rw [hdet]
  have : 0 < Complex.normSq z + Complex.normSq w := by
    rcases h with h | h
    · have := Complex.normSq_pos.mpr h; have := Complex.normSq_nonneg w; linarith
    · have := Complex.normSq_pos.mpr h; have := Complex.normSq_nonneg z; linarith
  exact_mod_cast this.ne'
