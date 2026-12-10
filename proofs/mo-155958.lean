import OMAStatements.S_mo_155958

open OMA.S_mo_155958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155958.main) := by
  intro h
  have hc : Nat.Coprime 6 5 := by decide
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 5, 3]
  have hd : M.det = 1 := by
    simp [M, Matrix.det_fin_two_of]
  have hp : (5 : ℤ) ∣ M 1 0 := by
    simp [M]
  obtain ⟨m, hm⟩ := h 6 5 hc M hd hp
  simp [M, Matrix.mul_apply, Fin.sum_univ_two] at hm
  omega
