import OMAStatements.S_mo_430534

open OMA.S_mo_430534 Matrix

namespace OMA.X_mo_430534

theorem qz_pos : IsQZ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 1 1 := by
  refine ⟨by simp, by simp, fun i j h => ⟨?_, ?_⟩, by simp, by simp⟩ <;>
    exact Matrix.one_apply_ne (ne_of_gt h)

theorem qz_neg : IsQZ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) 1 1 (-1) := by
  refine ⟨by simp, by simp, fun i j h => ⟨?_, ?_⟩, by simp, by simp⟩ <;>
    exact Matrix.one_apply_ne (ne_of_gt h)

theorem obj_pos : objective (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 = 8 := by
  simp [objective, Fin.sum_univ_two, Matrix.one_apply]; norm_num

theorem obj_neg : objective (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (-1) = 0 := by
  simp [objective, Fin.sum_univ_two, Matrix.one_apply]

end OMA.X_mo_430534

open OMA.X_mo_430534 in
theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  refine ⟨1, 1, by simp, by simp, fun f => ?_⟩
  by_cases hf : f 1 1 = 8
  · exact ⟨-1, 1, 1, -1, qz_neg, by rw [obj_neg, hf]; norm_num⟩
  · exact ⟨1, 1, 1, 1, qz_pos, by rw [obj_pos]; exact fun h => hf h.symm⟩
