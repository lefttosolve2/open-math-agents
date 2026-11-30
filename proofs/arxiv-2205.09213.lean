import OMAStatements.S_arxiv_2205_09213
import Mathlib

-- Problem: arXiv 2205.09213, Lemma l: bpm (convex splitting)
-- Credit: @yhay81
-- Counterexample: N = 2, B = [[0, -1], [-1, 0]] (symmetric, spectrum {1, -1}, so lambda = 1;
-- off-diagonal entries negative, so beta = 0). Then B- = I - B = [[1, 1], [1, 1]] and
-- v = (1, -1) gives v^T B- v = 0, so B- is only positive semidefinite.

open OMA.S_arxiv_2205_09213

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro h
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, 0] with hB
  have hdet : ∀ μ : ℝ, (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) μ - B).det = μ ^ 2 - 1 := by
    intro μ
    rw [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
    simp [hB]; ring
  have hsym : B.IsSymm := by
    unfold Matrix.IsSymm; ext i j; fin_cases i <;> fin_cases j <;> simp [hB]
  have hspec : IsGreatest ((fun μ => |μ|) '' spectrum ℝ B) 1 := by
    constructor
    · refine ⟨1, ?_, abs_one⟩
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, hdet]; norm_num
    · rintro _ ⟨μ, hμ, rfl⟩
      by_contra hc
      push Not at hc
      apply spectrum.mem_iff.1 hμ
      rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
      have : 1 < μ ^ 2 := by
        have := sq_abs μ; nlinarith [abs_nonneg μ]
      linarith
  have hbeta : IsGreatest (insert 0 {x | ∃ i j, i ≠ j ∧ B i j = x}) (0 : ℝ) := by
    constructor
    · exact Set.mem_insert _ _
    · rintro x (rfl | ⟨i, j, hij, rfl⟩)
      · exact le_rfl
      · fin_cases i <;> fin_cases j <;> simp [hB] at hij ⊢
  obtain ⟨_, hpd, _, _⟩ := h 2 B 1 0 hsym hspec one_pos hbeta
  have := hpd.dotProduct_mulVec_pos (x := ![1, -1]) (by
    intro h0; have := congrFun h0 0; simp at this)
  simp [hB, Bplus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
