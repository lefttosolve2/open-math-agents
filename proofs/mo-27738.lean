import OMAStatements.S_mo_27738

open OMA.S_mo_27738

theorem OMA.solution : type_of% @OMA.S_mo_27738.main := by
  intro n a x
  simp only [solutions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2.symm
  · intro h
    refine ⟨fun i => ?_, h.symm⟩
    have hi : (x i)^2 ≤ ∑ j, (x j)^2 :=
      Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq : |x i|^2 ≤ |a|^2 := by rw [sq_abs, sq_abs]; omega
    have hab : |x i| ≤ |a| := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq
    exact abs_le.mp hab
