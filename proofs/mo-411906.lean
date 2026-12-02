import OMAStatements.S_mo_411906

theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro heq
  let A : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0]
  have hrank : A.rank = 1 := by
    let e0 : Fin 2 → ℂ := ![1, 0]
    have hrange : LinearMap.range A.mulVecLin = Submodule.span ℂ {e0} := by
      ext v
      simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨w 0, ?_⟩
        ext i
        fin_cases i <;> simp [A, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · rintro ⟨c, rfl⟩
        refine ⟨![c, 0, 0], ?_⟩
        ext i
        fin_cases i <;> simp [A, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [Matrix.rank, hrange]
    refine finrank_span_singleton ?_
    intro h0
    have := congrFun h0 0
    simp [e0] at this
  have hcone : A ∈ OMA.S_mo_411906.cone := ⟨A, 1, hrank, by simp⟩
  have hprop : A ∈ OMA.S_mo_411906.proposed := heq ▸ hcone
  simp [OMA.S_mo_411906.proposed, A] at hprop
