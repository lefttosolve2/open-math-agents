import OMAStatements.S_mo_430534
import Mathlib

open Matrix
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := -1
  refine ⟨I, I, ?_, ?_, ?_⟩
  · simp [I]
  · simp [I]
  · intro f
    by_cases h : f I I = 8
    · refine ⟨N, I, I, N, ?_, ?_⟩
      · unfold OMA.S_mo_430534.IsQZ
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [N]
        · simp [N]
        · intro i j hij
          simp [I, Matrix.one_apply, ne_of_gt hij]
        · simp [N, I]
        · simp [N, I]
      · intro heq
        have ho : OMA.S_mo_430534.objective N I I N = 0 := by
          simp [OMA.S_mo_430534.objective, N, I]
        have hz : f I I = 0 := by
          linarith
        linarith
    · refine ⟨I, I, I, I, ?_, ?_⟩
      · unfold OMA.S_mo_430534.IsQZ
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [I]
        · simp [I]
        · intro i j hij
          simp [I, Matrix.one_apply, ne_of_gt hij]
        · simp [I]
        · simp [I]
      · intro heq
        have ho : OMA.S_mo_430534.objective I I I I = 8 := by
          simp [OMA.S_mo_430534.objective, I]
          norm_num
        have hh : f I I = 8 := by
          rw [← heq]
          exact ho
        exact h hh
