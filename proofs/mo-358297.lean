import OMAStatements.S_mo_358297

theorem OMA.solution : type_of% @OMA.S_mo_358297.main := by
  constructor
  · intro e ⟨i, j, hij⟩
    have hlt : (Finset.univ.filter fun ij : Fin 2 × Fin 2 => e ij.1 ij.2 = true) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have hmem : (i, j) ∈ Finset.univ.filter fun ij : Fin 2 × Fin 2 => e ij.1 ij.2 = true := by
        rw [h]; exact Finset.mem_univ _
      rw [Finset.mem_filter] at hmem
      simp [hij] at hmem
    have hcard := Finset.card_lt_card hlt
    have huniv : (Finset.univ : Finset (Fin 2 × Fin 2)).card = 4 := by decide
    rw [OMA.S_mo_358297.edgeCount]
    omega
  · refine ⟨fun i j => !(i == 0 && j == 0), ⟨0, 0, by decide⟩, by decide⟩
