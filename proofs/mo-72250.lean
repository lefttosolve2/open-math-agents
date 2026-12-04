import OMAStatements.S_mo_72250
import Mathlib

-- The matrix factors as A * B with A of width 2 (columns e_r, e_s) and B with rows v, w,
-- so its rank is at most rank A <= 2.

theorem OMA.solution : type_of% @OMA.S_mo_72250.main := by
  intro m n r s v w
  let A : Matrix (Fin m) (Fin 2) ℝ := fun i k =>
    if k = 0 then (if i = r then 1 else 0) else (if i = s then 1 else 0)
  let B : Matrix (Fin 2) (Fin n) ℝ := fun k j => if k = 0 then v j else w j
  have h : (fun i j => (if i = r then v j else 0) + (if i = s then w j else 0) :
      Matrix (Fin m) (Fin n) ℝ) = A * B := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    show (if i = r then v j else 0) + (if i = s then w j else 0)
      = (if (0 : Fin 2) = 0 then (if i = r then (1 : ℝ) else 0) else (if i = s then 1 else 0))
          * (if (0 : Fin 2) = 0 then v j else w j)
        + (if (1 : Fin 2) = 0 then (if i = r then (1 : ℝ) else 0) else (if i = s then 1 else 0))
          * (if (1 : Fin 2) = 0 then v j else w j)
    by_cases h1 : i = r <;> by_cases h2 : i = s <;> simp [h1, h2]
  rw [h]
  calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width A
    _ = 2 := Fintype.card_fin 2
