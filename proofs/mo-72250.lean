import OMAStatements.S_mo_72250
import Mathlib

open OMA.S_mo_72250 in
theorem OMA.solution : type_of% @OMA.S_mo_72250.main := by
  intro m n r s v w
  let P : Matrix (Fin m) (Fin 2) ℝ := Matrix.of fun i k => if k = 0 then (if i = r then 1 else 0) else (if i = s then 1 else 0)
  let Q : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j => if k = 0 then v j else w j
  have h : (fun i j => (if i = r then v j else 0) +
      (if i = s then w j else 0) : Matrix (Fin m) (Fin n) ℝ) = P * Q := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [P, Q, Matrix.of_apply]
    split_ifs <;> simp_all
  rw [h]
  calc (P * Q).rank ≤ Q.rank := Matrix.rank_mul_le_right P Q
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_height Q
    _ = 2 := by simp
