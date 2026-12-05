import OMAStatements.S_mo_245331

/-!
# Proof of OMA.S_mo_245331.main

The explicit counterexample `a = !![0, 1; 0, 0]` satisfies `a * star a + 1 = !![2, 0; 0, 1]`,
which is invertible with inverse `!![2⁻¹, 0; 0, 1]`. Evaluating the `(Sum.inr 0, Sum.inr 0)` entry
of `β(a)²` and `β(a)` yields `4⁻¹ = 2⁻¹`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_245331.main := by
  intro h
  let a : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![(2 : ℂ)⁻¹, 0; 0, 1]
  have hM : a * star a + 1 = !![2, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.star_apply,
        Fin.sum_univ_two, a, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] <;> norm_num
  have hMB : (a * star a + 1) * B = 1 := by
    rw [hM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hBM : B * (a * star a + 1) = 1 := by
    rw [hM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hunit : IsUnit (a * star a + 1) := ⟨⟨a * star a + 1, B, hMB, hBM⟩, rfl⟩
  have hinv : (a * star a + 1)⁻¹ = B := Matrix.inv_eq_left_inv hBM
  have heq := congrArg (fun M => M (Sum.inr 0) (Sum.inr 0)) (h a hunit)
  rw [hinv] at heq
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.star_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, B, a] at heq
  norm_num [star_zero, star_one] at heq
