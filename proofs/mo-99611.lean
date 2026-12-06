import OMAStatements.S_mo_99611

open scoped BigOperators
open OMA.S_mo_99611

namespace OMA.TracePerturbation

private theorem modalTranspose {n : ℕ} (U : Mat n) (d : Fin n → ℝ) :
    (modal U d).transpose = modal U d := by
  simp [modal, Matrix.transpose_mul, mul_assoc]

private theorem modalMul {n : ℕ} (U : Mat n) (d e : Fin n → ℝ)
    (hU : U.transpose * U = 1) :
    modal U d * modal U e = modal U (fun i => d i * e i) := by
  calc
    modal U d * modal U e =
      U * (Matrix.diagonal d * (U.transpose * U) * Matrix.diagonal e) * U.transpose := by
        simp only [modal, mul_assoc]
    _ = modal U (fun i => d i * e i) := by
      simp [hU, modal, Matrix.diagonal_mul_diagonal]

private theorem truncatedMul {n k : ℕ} (V : Mat n) (d : Fin n → ℝ)
    (hV : V.transpose * V = 1) :
    modal V (head k d) * modal V d = modal V (head k d) * modal V (head k d) := by
  rw [modalMul _ _ _ hV, modalMul _ _ _ hV]
  congr 1
  funext i
  by_cases hi : i.val < k <;> simp [head, hi]

private theorem traceSquareNonneg {n : ℕ} (D : Mat n) (hD : D.transpose = D) :
    0 ≤ Matrix.trace (D * D) := by
  calc
    0 ≤ Matrix.trace (D * D.transpose) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    _ = Matrix.trace (D * D) := by rw [hD]

end OMA.TracePerturbation

open OMA.TracePerturbation

theorem OMA.solution : type_of% @OMA.S_mo_99611.main := by
  intro n k _ A B U V σ γ _ _ _ _ _ hV hA hM
  dsimp only
  let C := modal V (head k γ)
  let E := A - modal U (head k σ)
  let D := C - (1/2 : ℝ) • E
  change -(1/4 : ℝ) * Matrix.trace (E * E) ≤
    Matrix.trace (C * (modal U (head k σ) + B))
  have hD : D.transpose = D := by
    simp [D, C, E, hA, modalTranspose]
  have hp := traceSquareNonneg D hD
  have hexpand :
      Matrix.trace (D * D) =
        Matrix.trace (C * C) - Matrix.trace (C * E) + (1/4 : ℝ) * Matrix.trace (E * E) := by
    simp only [D, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm E C]
    ring
  have hc : C * (A + B) = C * C := by
    rw [hM]
    exact truncatedMul V γ hV
  have hsplit : modal U (head k σ) + B = A + B - E := by
    dsimp [E]
    abel
  conv_rhs => rw [hsplit, mul_sub, hc, Matrix.trace_sub]
  linarith [hexpand]
