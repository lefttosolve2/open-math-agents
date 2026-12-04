import OMAStatements.S_arxiv_1810_12693
import Mathlib

/-!
Transposing a matrix over the opposite ring and removing `op` entrywise reverses products and
sends `1` to `1`; the same holds for transposing and applying `op`. Hence `g ↦ (g⁻¹)ᵀ` (entries
moved to `D`) is a multiplicative map between the unit groups, with inverse given by the same
recipe in the other direction.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_12693.main := by
  intro D _ m
  have hφ : ∀ A B : Matrix (Fin m) (Fin m) Dᵐᵒᵖ,
      (A * B).transpose.map MulOpposite.unop =
        B.transpose.map MulOpposite.unop * A.transpose.map MulOpposite.unop := by
    intro A B
    ext i j
    simp [Matrix.mul_apply]
  have hψ : ∀ A B : Matrix (Fin m) (Fin m) D,
      (A * B).transpose.map MulOpposite.op =
        B.transpose.map MulOpposite.op * A.transpose.map MulOpposite.op := by
    intro A B
    ext i j
    simp [Matrix.mul_apply]
  have hφ1 : (1 : Matrix (Fin m) (Fin m) Dᵐᵒᵖ).transpose.map MulOpposite.unop = 1 := by
    rw [Matrix.transpose_one]
    exact Matrix.map_one _ MulOpposite.unop_zero MulOpposite.unop_one
  have hψ1 : (1 : Matrix (Fin m) (Fin m) D).transpose.map MulOpposite.op = 1 := by
    rw [Matrix.transpose_one]
    exact Matrix.map_one _ MulOpposite.op_zero MulOpposite.op_one
  refine ⟨
    { toFun := fun g =>
        ⟨(g⁻¹ : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ).val.transpose.map MulOpposite.unop,
          g.val.transpose.map MulOpposite.unop,
          by rw [← hφ, Units.mul_inv, hφ1],
          by rw [← hφ, Units.inv_mul, hφ1]⟩
      invFun := fun h =>
        ⟨(h⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ).val.transpose.map MulOpposite.op,
          h.val.transpose.map MulOpposite.op,
          by rw [← hψ, Units.mul_inv, hψ1],
          by rw [← hψ, Units.inv_mul, hψ1]⟩
      left_inv := fun g => Units.ext (Matrix.ext fun _ _ => rfl)
      right_inv := fun h => Units.ext (Matrix.ext fun _ _ => rfl)
      map_mul' := fun g h => Units.ext (by
        show ((g * h)⁻¹ : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ).val.transpose.map MulOpposite.unop =
          (g⁻¹ : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ).val.transpose.map MulOpposite.unop *
            (h⁻¹ : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ).val.transpose.map MulOpposite.unop
        rw [mul_inv_rev, Units.val_mul, hφ]) },
    fun g => rfl⟩
