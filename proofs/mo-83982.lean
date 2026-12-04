import OMAStatements.S_mo_83982
import Mathlib

open OMA.S_mo_83982 Matrix in
-- The form is invariant under g when g^T Q g = Q.
theorem OMA.form_inv (g : Matrix (Fin 9) (Fin 9) ℤ) (hg : g.transpose * Q * g = Q)
    (x y : Fin 9 → ℤ) : g.mulVec x ⬝ᵥ Q.mulVec (g.mulVec y) = x ⬝ᵥ Q.mulVec y := by
  have e : g.mulVec x = Matrix.vecMul x g.transpose := (Matrix.vecMul_transpose g x).symm
  rw [e, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg]

-- Squares are congruent to their roots mod 2.
theorem OMA.sq_mod_two (a : ℤ) : (a * a) % 2 = a % 2 := by
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [Int.mul_emod, h]

open OMA.S_mo_83982 Matrix in
-- Vectors orthogonal to v have even norm.
theorem OMA.even_perp (y : Fin 9 → ℤ) (h1 : y ⬝ᵥ Q.mulVec v = 0) (h2 : y ⬝ᵥ Q.mulVec y = 1) :
    False := by
  simp [Q, v, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Matrix.diagonal] at h1 h2
  have s0 := OMA.sq_mod_two (y 0)
  have s1 := OMA.sq_mod_two (y 1)
  have s2 := OMA.sq_mod_two (y 2)
  have s3 := OMA.sq_mod_two (y 3)
  have s4 := OMA.sq_mod_two (y 4)
  have s5 := OMA.sq_mod_two (y 5)
  have s6 := OMA.sq_mod_two (y 6)
  have s7 := OMA.sq_mod_two (y 7)
  have s8 := OMA.sq_mod_two (y 8)
  omega

open OMA.S_mo_83982 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_83982.main := by
  have e0u : (Pi.single 0 1 : Fin 9 → ℤ) ⬝ᵥ Q.mulVec u = 0 := by
    simp [Q, u, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Matrix.diagonal]
  have e0e0 : (Pi.single 0 1 : Fin 9 → ℤ) ⬝ᵥ Q.mulVec (Pi.single 0 1) = 1 := by
    simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Matrix.diagonal]
  refine ⟨?_, ?_, ?_⟩
  · simp [Q, u, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Matrix.diagonal]
  · simp [Q, v, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Matrix.diagonal]
  · rintro ⟨g, hg, h | h⟩
    · apply OMA.even_perp (g.mulVec (Pi.single 0 1))
      · rw [← h, OMA.form_inv g hg]; exact e0u
      · rw [OMA.form_inv g hg]; exact e0e0
    · have hQQ : Q * Q = 1 := by
        simp [Q, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        intro i
        fin_cases i <;> simp
      have hleft : (Q * g.transpose * Q) * g = 1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g.transpose, hg, hQQ]
      have hright : g * (Q * g.transpose * Q) = 1 := mul_eq_one_comm.mp hleft
      set y := (Q * g.transpose * Q).mulVec (Pi.single 0 1) with hy
      have gy : g.mulVec y = Pi.single 0 1 := by
        rw [hy, Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
      apply OMA.even_perp y
      · rw [← OMA.form_inv g hg, gy, h]; exact e0u
      · rw [← OMA.form_inv g hg, gy]; exact e0e0
