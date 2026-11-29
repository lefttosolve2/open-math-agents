import OMAStatements.S_mo_245231
import Mathlib

open OMA.S_mo_245231

theorem OMA.solution : type_of% @OMA.S_mo_245231.main := by
  intro H K _ _ _ _ _ _ D A hA h x
  rcases h with ⟨S, hS, hI⟩ | ⟨B, hB, hI⟩
  · obtain ⟨y, hy, hAy⟩ := hI x
    have h1 : inner ℝ ((D.adjoint.comp D) (A x)) (x : H) = inner ℝ (S (A x)) (S (x : H)) := by
      rw [← hS]
      simp [ContinuousLinearMap.adjoint_inner_left]
    rw [h1, ← hAy, ← hy]
    exact hA y
  · obtain ⟨y, hy, hBy⟩ := hI x
    have h1 : inner ℝ ((D.adjoint.comp D) (A x)) (x : H) = inner ℝ (D (A x)) (D (x : H)) := by
      simp [ContinuousLinearMap.adjoint_inner_left]
    rw [h1, ← hBy, ← hy]
    exact hB y
