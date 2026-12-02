import OMAStatements.S_mo_253095
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253095.main := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨![![0, 1], ![1, 0]],
      ![![1, -1], ![1, 1]],
      by intro i j; fin_cases i <;> fin_cases j <;> simp,
      by
        intro x i k
        fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring⟩
  · exact ⟨![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]],
      ![![1, -1, -1, -1], ![1, 1, -1, 1], ![1, 1, 1, -1], ![1, -1, 1, 1]],
      by intro i j; fin_cases i <;> fin_cases j <;> simp,
      by
        intro x i k
        fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring⟩
  · exact ⟨![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 0, 3, 2, 5, 4, 7, 6], ![2, 3, 0, 1, 6, 7, 4, 5], ![3, 2, 1, 0, 7, 6, 5, 4], ![4, 5, 6, 7, 0, 1, 2, 3], ![5, 4, 7, 6, 1, 0, 3, 2], ![6, 7, 4, 5, 2, 3, 0, 1], ![7, 6, 5, 4, 3, 2, 1, 0]],
      ![![1, -1, -1, -1, -1, -1, -1, -1], ![1, 1, -1, 1, -1, 1, 1, -1], ![1, 1, 1, -1, -1, -1, 1, 1], ![1, -1, 1, 1, -1, 1, -1, 1], ![1, 1, 1, 1, 1, -1, -1, -1], ![1, -1, 1, -1, 1, 1, 1, -1], ![1, -1, -1, 1, 1, -1, 1, 1], ![1, 1, -1, -1, 1, 1, -1, 1]],
      by intro i j; fin_cases i <;> fin_cases j <;> simp,
      by
        intro x i k
        fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring⟩
