import OMAStatements.S_mo_237041

open OMA.S_mo_237041

theorem OMA.solution : type_of% @OMA.S_mo_237041.main := by
  intro n m t
  let u : Matrix (Fin n) (Fin 1) ℚ := fun i _ => t ^ i.val
  let v : Matrix (Fin 1) (Fin m) ℚ := fun _ j => t ^ j.val
  have h : (fun (i : Fin n) (j : Fin m) => t ^ (i.val + j.val)) = u * v := by
    ext i j
    rw [Matrix.mul_apply]
    rw [pow_add]
    simp [u, v]
  rw [h]
  have hu : Matrix.rank u ≤ 1 := by
    simpa using Matrix.rank_le_card_width u
  exact (Matrix.rank_mul_le_left u v).trans hu
