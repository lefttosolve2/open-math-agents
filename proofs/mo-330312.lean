import OMAStatements.S_mo_330312

namespace OMA.P_mo_330312
open OMA.S_mo_330312

theorem solution : ∀ (n : ℕ) (R : Type) [Ring R] [StarRing R]
    (u : Matrix (Fin n) (Fin n) R),
    (∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j) →
    Matrix.conjTranspose u * u = 1 → ∀ j, ∑ i, u i j = 1 := by
  intro n R _ _ u hproj hunit j
  have hjj : (Matrix.conjTranspose u * u) j j = (1 : Matrix (Fin n) (Fin n) R) j j := by
    rw [hunit]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
  rw [← hjj]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hproj i j).1, (hproj i j).2]

end OMA.P_mo_330312

theorem OMA.solution : type_of% @OMA.S_mo_330312.main := OMA.P_mo_330312.solution
