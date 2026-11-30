import OMAStatements.S_mo_315293
import Mathlib

namespace OMA.P315293

/-- A real symmetric matrix whose square is zero is zero. -/
lemma symm_sq_zero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsSymm) (h2 : S * S = 0) :
    S = 0 := by
  ext i j
  have hii : (S * S) i i = 0 := by rw [h2]; rfl
  rw [Matrix.mul_apply] at hii
  have hsq : ∑ k, S i k * S i k = 0 := by
    rw [← hii]
    apply Finset.sum_congr rfl
    intro k _
    rw [hS.apply k i]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (S i k))).mp hsq j
    (Finset.mem_univ _)
  simpa using mul_self_eq_zero.mp hall

end OMA.P315293

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315293.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hns : ¬ A.IsSymm := by
    intro hs
    have := hs.apply 0 1
    simp [A] at this
  have hchar : A.charpoly = Polynomial.X ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [A]
  have hspl : A.charpoly.Splits := by
    rw [hchar]
    exact Polynomial.Splits.X_pow 2
  obtain ⟨P, hP⟩ := h 2 A hns hspl
  have hA2 : A * A = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hPinv : (P⁻¹).val * P.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hS2 : (P.val * A * (P⁻¹).val) * (P.val * A * (P⁻¹).val) = 0 := by
    calc (P.val * A * (P⁻¹).val) * (P.val * A * (P⁻¹).val)
        = P.val * A * ((P⁻¹).val * P.val) * A * (P⁻¹).val := by
          simp only [Matrix.mul_assoc]
      _ = P.val * (A * A) * (P⁻¹).val := by
          rw [hPinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hA2]; simp
  have hS0 := OMA.P315293.symm_sq_zero _ hP hS2
  have hA0 : A = 0 := by
    calc A = (P⁻¹).val * (P.val * A * (P⁻¹).val) * P.val := by
          simp only [← Matrix.mul_assoc]
          rw [hPinv, Matrix.one_mul, Matrix.mul_assoc, hPinv, Matrix.mul_one]
      _ = 0 := by rw [hS0]; simp
  have h01 : A 0 1 = 1 := by simp [A]
  rw [hA0] at h01
  simp at h01
