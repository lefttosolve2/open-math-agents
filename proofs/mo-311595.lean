import OMAStatements.S_mo_311595
import Mathlib

/-!
# Proof of mo-311595

Verifies the `2 × 2` SDP example directly: `A.trace = -1`, `A.charpoly = (X + 1/2)^2`,
`X ⪰ 0`, `-(A * X + X * Aᵀ) = diag(1, 0) ⪰ 0`, `(1/2) I - X ⪰ 0`, and `(A * X).trace = -1/2`.
-/

namespace OMA.P_mo_311595

open OMA.S_mo_311595

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt3_lt_two : Real.sqrt 3 < 2 := by
  nlinarith [sqrt3_sq, sqrt3_pos]

private lemma diag_posSemidef {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x
    have hsum : ∀ (f : Fin 2 → ℝ → ℝ), (∀ i, f i 0 = 0) →
        x.sum f = f 0 (x 0) + f 1 (x 1) := fun f hf => by
      rw [Finsupp.sum_fintype _ _ hf, Fin.sum_univ_two]
    rw [hsum _ (fun _ => by simp)]
    rw [hsum _ (fun _ => by simp), hsum _ (fun _ => by simp)]
    simp
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem main_proof :
    A.trace = -1 ∧ A.charpoly = (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2 ∧
    X.PosSemidef ∧ (-(A * X + X * A.transpose)).PosSemidef ∧
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X).PosSemidef ∧
    (A * X).trace = -1 / 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have hpos : 0 < Real.sqrt 3 := sqrt3_pos
  have hlt : Real.sqrt 3 < 2 := sqrt3_lt_two
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · rw [Matrix.charpoly_fin_two]
    have htr : A.trace = -1 := by simp [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hdet : A.det = 1 / 4 := by
      rw [Matrix.det_fin_two]
      simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [hs3]
    rw [htr, hdet, map_neg, map_one, neg_mul, sub_neg_eq_add, one_mul]
    have hc1 : Polynomial.C (1 / 4 : ℝ) = Polynomial.C (1 / 2 : ℝ) ^ 2 := by
      rw [← map_pow]; norm_num
    have hc2 : (2 : Polynomial ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
    rw [hc1]
    linear_combination -Polynomial.X * hc2
  · refine diag_posSemidef (by norm_num) ?_
    rw [← neg_div, neg_sub]
    exact div_nonneg (by linarith) (by linarith)
  · have hmat : -(A * X + X * A.transpose) = !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, A, X]
         norm_num
         try (field_simp [show Real.sqrt 3 + 2 ≠ 0 by linarith]; ring))
    rw [hmat]
    exact diag_posSemidef (by norm_num) (by norm_num)
  · have hmat : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - X =
        !![0, 0; 0, Real.sqrt 3 / (Real.sqrt 3 + 2)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [X]; try (field_simp [show Real.sqrt 3 + 2 ≠ 0 by linarith]; ring))
    rw [hmat]
    exact diag_posSemidef (by norm_num) (div_nonneg hpos.le (by linarith))
  · simp [A, X, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

end OMA.P_mo_311595

theorem OMA.solution : type_of% @OMA.S_mo_311595.main := OMA.P_mo_311595.main_proof
