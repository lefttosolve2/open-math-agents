import OMAStatements.S_arxiv_2604_26696
import Mathlib

open OMA.S_arxiv_2604_26696 in
theorem OMA.rot_aux (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x y : Fin 4 → ℝ) :
    wedgeCoord (rotate c s x) (rotate c s y) 0 1 = wedgeCoord x y 0 1 ∧
    wedgeCoord (rotate c s x) (rotate c s y) 2 3 = wedgeCoord x y 2 3 ∧
    wedgeCoord (rotate c s x) (rotate c s y) 0 2 + wedgeCoord (rotate c s x) (rotate c s y) 1 3
      = wedgeCoord x y 0 2 + wedgeCoord x y 1 3 ∧
    wedgeCoord (rotate c s x) (rotate c s y) 0 3 - wedgeCoord (rotate c s x) (rotate c s y) 1 2
      = wedgeCoord x y 0 3 - wedgeCoord x y 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [wedgeCoord, rotate]
    linear_combination (x 0 * y 1 - x 1 * y 0) * h
  · simp [wedgeCoord, rotate]
    linear_combination (x 2 * y 3 - x 3 * y 2) * h
  · simp [wedgeCoord, rotate]
    linear_combination (x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1) * h
  · simp [wedgeCoord, rotate]
    linear_combination (x 0 * y 3 - x 1 * y 2 + x 2 * y 1 - x 3 * y 0) * h

open OMA.S_arxiv_2604_26696 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26696.main := by
  intro lam σ c s h
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp [metric, rotate]
    linear_combination (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) * h
  · intro x
    funext i
    fin_cases i <;> simp [rotate, complexStructure] <;> ring
  · intro x y z w
    obtain ⟨a1, a2, a3, a4⟩ := OMA.rot_aux c s h x y
    obtain ⟨b1, b2, b3, b4⟩ := OMA.rot_aux c s h z w
    simp only [curvature]
    rw [a1, a2, a3, a4, b1, b2, b3, b4]
