import OMAStatements.S_mo_310019
import Mathlib

open OMA.S_mo_310019

private lemma pd2 (a b c : ℝ) (ha : 0 < a) (hd : b ^ 2 < a * c) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  .of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp) fun x hx => by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial, Pi.star_apply]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 => hx (by ext i; fin_cases i <;> assumption)
      nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero h1)]
    · nlinarith [sq_nonneg (b * x 0 + c * x 1), mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero h0), sq_nonneg b]

theorem OMA.solution : type_of% @OMA.S_mo_310019.main := by
  refine ⟨fun n A B P ⟨hP, hA⟩ ⟨_, hB⟩ => ⟨hP, ?_⟩,
    !![-1, 3; 0, -1], !![-1, 0; 3, -1], !![1, 0; 0, 3], !![3, 0; 0, 1], ?_, ?_, ?_⟩
  · convert hA.add hB using 1
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  · refine ⟨pd2 1 0 3 (by norm_num) (by norm_num), ?_⟩
    convert pd2 2 (-3) 6 (by norm_num) (by norm_num) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · refine ⟨pd2 3 0 1 (by norm_num) (by norm_num), ?_⟩
    convert pd2 6 (-3) 2 (by norm_num) (by norm_num) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · have hv : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
    refine ⟨⟨![1, 1], hv, by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩, ?_⟩
    rintro ⟨R, hR, hN⟩
    have h1 := hR.dotProduct_mulVec_pos hv
    have h2 := hN.dotProduct_mulVec_pos hv
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2; linarith
