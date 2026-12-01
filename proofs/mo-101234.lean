import OMAStatements.S_mo_101234
import Mathlib

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_101234.main := by
  constructor
  · intro n A v ρ hA hv hρ he i j
    have hsum (l : Fin n) : ∑ k, A l k * v k = ρ * v l := congrFun he l
    -- Normalize the terms in row j by the corresponding eigenvector equation.
    let w : Fin n → ℝ := fun k => A j k * v k / (ρ * v j)
    refine ⟨w, fun k => div_pos (mul_pos (hA j k) (hv k)) (mul_pos hρ (hv j)), ?_, ?_⟩
    · simp only [w, ← Finset.sum_div, hsum, div_self (mul_pos hρ (hv j)).ne']
    · calc
        v i / v j = (ρ * v i) / (ρ * v j) := by field_simp [hρ.ne']
        _ = ∑ k, (A i k * v k) / (ρ * v j) := by rw [← Finset.sum_div, hsum]
        _ = ∑ k, w k * (A i k / A j k) := by
          apply Finset.sum_congr rfl
          intro k _
          dsimp [w]
          field_simp [(hA j k).ne']
  · intro ρ T hρ hT
    let v : Fin 2 → ℝ := ![1, T]
    have hv (i : Fin 2) : 0 < v i := by
      fin_cases i
      · norm_num [v]
      · simpa [v] using (show 0 < T by linarith)
    -- This rank-one matrix maps v to ρ • v and satisfies A² = ρ • A.
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => ρ * v i / (2 * v j)
    refine ⟨A, v, fun i j => div_pos (mul_pos hρ (hv i)) (mul_pos (by norm_num) (hv j)), hv, ?_, ?_, rfl, rfl⟩
    · funext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, A]
      field_simp [(hv 0).ne', (hv 1).ne']
      ring
    · apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      dsimp only [A]
      field_simp [(hv 0).ne', (hv 1).ne', (hv j).ne']
      ring
