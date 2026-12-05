import OMAStatements.S_mo_201487
import Mathlib

/-!
Prove everything for arbitrary n a b. Entry by entry, the reordered matrix is
fromBlocks D T T Dᵀ (a parity argument on the offsets). The pivot D is unit lower
bidiagonal, so its determinant is 1 and it is invertible; the block factorisation
then follows by multiplying out, and the determinant identity follows from it.
-/

open Matrix in
open OMA.S_mo_201487 in
theorem OMA.solution : type_of% @OMA.S_mo_201487.main := by
  have key : ∀ n a b : ℕ,
      let A := bands n a b
      let T := evenBands n a b
      let D := pivot n
      let S := Dᵀ - T * D⁻¹ * T
      let A' := A.submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i))
      D.det = 1 ∧ A'.det = S.det ∧
        A' = fromBlocks 1 0 (T * D⁻¹) 1 *
          fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
    intro n a b A T D S A'
    have hA : A' = fromBlocks D T T Dᵀ := by
      ext (i | i) (j | j)
      · show (if atOffset 1 (2 * i.val) (2 * j.val + 1) ∨ atOffset (2 * a) (2 * i.val) (2 * j.val + 1)
            ∨ atOffset (2 * b) (2 * i.val) (2 * j.val + 1) then (1 : ℚ) else 0)
          = if i.val = j.val ∨ i.val = j.val + 1 then 1 else 0
        exact if_congr (by unfold atOffset; omega) rfl rfl
      · show (if atOffset 1 (2 * i.val) (2 * j.val) ∨ atOffset (2 * a) (2 * i.val) (2 * j.val)
            ∨ atOffset (2 * b) (2 * i.val) (2 * j.val) then (1 : ℚ) else 0)
          = if atOffset a i.val j.val ∨ atOffset b i.val j.val then 1 else 0
        exact if_congr (by unfold atOffset; omega) rfl rfl
      · show (if atOffset 1 (2 * i.val + 1) (2 * j.val + 1)
            ∨ atOffset (2 * a) (2 * i.val + 1) (2 * j.val + 1)
            ∨ atOffset (2 * b) (2 * i.val + 1) (2 * j.val + 1) then (1 : ℚ) else 0)
          = if atOffset a i.val j.val ∨ atOffset b i.val j.val then 1 else 0
        exact if_congr (by unfold atOffset; omega) rfl rfl
      · show (if atOffset 1 (2 * i.val + 1) (2 * j.val) ∨ atOffset (2 * a) (2 * i.val + 1) (2 * j.val)
            ∨ atOffset (2 * b) (2 * i.val + 1) (2 * j.val) then (1 : ℚ) else 0)
          = if j.val = i.val ∨ j.val = i.val + 1 then 1 else 0
        exact if_congr (by unfold atOffset; omega) rfl rfl
    have hlow : D.IsLowerTriangular := by
      intro i j hij
      have h : i.val < j.val := hij
      show (if i.val = j.val ∨ i.val = j.val + 1 then (1 : ℚ) else 0) = 0
      exact if_neg (by omega)
    have hdet : D.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular D hlow]
      exact Finset.prod_eq_one (fun i _ =>
        show (if i.val = i.val ∨ i.val = i.val + 1 then (1 : ℚ) else 0) = 1 from
          if_pos (Or.inl rfl))
    have hu : IsUnit D.det := by
      rw [hdet]
      exact isUnit_one
    have hinv1 : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hu
    have hinv2 : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hu
    have e1 : D * (D⁻¹ * T) = T := by
      rw [← Matrix.mul_assoc, hinv1, Matrix.one_mul]
    have e2 : T * D⁻¹ * D = T := by
      rw [Matrix.mul_assoc, hinv2, Matrix.mul_one]
    have hfact : A' = fromBlocks 1 0 (T * D⁻¹) 1 *
        fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
      rw [hA, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, e1, e2]
      congr 1
      show Dᵀ = T * (D⁻¹ * T) + (Dᵀ - T * D⁻¹ * T)
      rw [← Matrix.mul_assoc]
      abel
    refine ⟨hdet, ?_, hfact⟩
    rw [hfact]
    simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, hdet, one_mul, mul_one]
  exact key 2621440 256 131072
