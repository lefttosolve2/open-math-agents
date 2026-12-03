import OMAStatements.S_mo_159779
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  have key : (fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 1 1 1 (-1)
    let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      fromBlocks ((1/2 : ℂ) • 1) ((1/2 : ℂ) • 1) ((1/2 : ℂ) • 1) ((-1/2 : ℂ) • 1)
    have hPQ : P * Q = 1 := by
      simp only [P, Q, fromBlocks_multiply, ← fromBlocks_one]
      congr 1 <;> simp <;> module
    have hD : Q * (fromBlocks A B B A * P) = fromBlocks (A + B) 0 0 (A - B) := by
      simp only [P, Q, fromBlocks_multiply]
      congr 1 <;> simp <;> module
    calc (fromBlocks A B B A).charpoly = (fromBlocks A B B A * P * Q).charpoly := by
          rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]
      _ = (Q * (fromBlocks A B B A * P)).charpoly := charpoly_mul_comm _ _
      _ = _ := by rw [hD, charpoly_fromBlocks_zero₁₂]
  refine ⟨key, fun μ => ?_⟩
  rw [key, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]
  rfl
