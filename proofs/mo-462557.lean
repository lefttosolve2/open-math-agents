import OMAStatements.S_mo_462557

open OMA.S_mo_462557

private def vertices : Fin 7 → Point :=
  ![(-1,-1,-1), (1/2,1/2,2), (-1,2,-1), (2,-1,2), (1/2,1/2,-1), (2,2,2), (-1,-1,-1)]

private theorem grid_thirds : ∀ x y z : Fin 2, ∃ i : Fin 6, ∃ k : Fin 4,
    pointOn vertices i ((k.val : ℚ) / 3) = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) := by
  unfold pointOn vertices
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_462557.main := by
  refine ⟨vertices, rfl, ?_, ?_, ?_⟩
  · unfold vertices
    decide +kernel
  · unfold vertices
    decide +kernel
  · intro x y z
    obtain ⟨i,k,hk⟩ := grid_thirds x y z
    refine ⟨i, (k.val : ℚ) / 3, by positivity, ?_, hk⟩
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show k.val ≤ 1*3 by omega))