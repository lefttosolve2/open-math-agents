import OMAStatements.S_mo_159779
import Mathlib

-- Proof against a statement another account has sent (pull request 134784); not merged yet.

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  set P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 1 1 1 (-1) with hP
  set Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fromBlocks ((1 / 2 : ℂ) • 1) ((1 / 2 : ℂ) • 1) ((1 / 2 : ℂ) • 1) (-((1 / 2 : ℂ) • 1)) with hQ
  have hQP : Q * P = 1 := by
    rw [hQ, hP, fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> simp <;> module
  have hPQ : P * Q = 1 := by
    rw [hQ, hP, fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> simp <;> module
  let u : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ˣ := ⟨Q, P, hQP, hPQ⟩
  have hconj : Q * fromBlocks A B B A * P = fromBlocks (A + B) 0 0 (A - B) := by
    rw [hQ, hP, fromBlocks_multiply, fromBlocks_multiply]
    congr 1 <;> simp <;> module
  have hchar : (fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    have h1 := charpoly_units_conj u (fromBlocks A B B A)
    have hu : (u : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = Q := rfl
    have hinv : Q⁻¹ = P := Matrix.inv_eq_left_inv hPQ
    rw [hu, hinv, hconj, charpoly_fromBlocks_zero₁₂] at h1
    exact h1.symm
  refine ⟨hchar, fun μ => ?_⟩
  rw [hchar, Polynomial.root_mul]
