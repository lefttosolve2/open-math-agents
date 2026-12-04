import OMAStatements.S_mo_313306

open OMA.S_mo_313306

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let d : Plane →ₗ[ℚ] Plane :=
    (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod
      (LinearMap.fst ℚ ℚ ℚ + (2 : ℚ) • LinearMap.snd ℚ ℚ ℚ)
  have hsurj : Function.Surjective d := by
    rintro ⟨x, y⟩
    refine ⟨(2 * x - y, y - x), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp [d] <;> ring
  have hr : LinearMap.range d = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hax : Module.finrank ℚ axis = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.snd ℚ ℚ ℚ)
    have hr2 : LinearMap.range (LinearMap.snd ℚ ℚ ℚ) = ⊤ :=
      LinearMap.range_eq_top.mpr (fun y => ⟨(0, y), rfl⟩)
    rw [hr2, finrank_top, Module.finrank_prod, Module.finrank_self] at h
    show Module.finrank ℚ (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) = 1
    omega
  have hq : Module.finrank ℚ (Plane ⧸ (⊤ : Submodule ℚ Plane)) = 0 := by
    have h := Submodule.finrank_quotient_add_finrank (⊤ : Submodule ℚ Plane)
    rw [finrank_top] at h
    omega
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [d]
  · simp [d]
  · simp [d]
  · simp [d]
  · rw [hr, top_inf_eq, hax]
    norm_num
  · rw [hr, hax, hq]
    norm_num
