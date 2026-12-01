import OMAStatements.S_mse_4848183

open OMA.S_mse_4848183

private theorem quarter_grid : ∀ x y z : Fin 3, ∃ i : Fin 12, ∃ t : Fin 5,
    pointOn i ((t.val : ℚ) / 4) = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) := by
  unfold pointOn ends
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  intro x y z
  obtain ⟨i,t,ht⟩ := quarter_grid x y z
  have hu : t.val ≤ 4 := by omega
  refine ⟨i, (t.val : ℚ) / 4, by positivity, ?_, ht⟩
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show t.val ≤ 1*4 by omega))