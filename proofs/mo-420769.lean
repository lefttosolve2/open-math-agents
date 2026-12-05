import OMAStatements.S_mo_420769

theorem OMA.solution : type_of% @OMA.S_mo_420769.main := by
  intro T _ U D M S _ _ _ _ _ _ _ _ _ _ _ _ hn i p j q hi hip hp hj hjq hq
  have hq0 x : q (j x) = 0 := LinearMap.mem_ker.1 (hjq ▸ j.mem_range_self x)
  have hb : Function.Bijective (q ∘ₗ i) := by
    refine (q ∘ₗ i).bijective_or_eq_zero.resolve_right fun hz => ?_
    have hle : i.range ≤ j.range := by rw [hjq]; rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hz x
    let f := (LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ i.codRestrict _ fun x => hle ⟨x, rfl⟩
    have hf : Function.Injective f := fun x y h => hi (congrArg Subtype.val ((LinearEquiv.ofInjective j hj).symm.injective h))
    refine hn ⟨.ofBijective f (f.bijective_or_eq_zero.resolve_right fun h => ?_)⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : U)
    exact hx (hf (by simp [h]))
  refine ⟨(LinearEquiv.ofBijective (p ∘ₗ j) ⟨fun x y h => ?_, fun s => ?_⟩).symm⟩
  · obtain ⟨u, hu⟩ : j x - j y ∈ i.range := by rw [hip, LinearMap.mem_ker, map_sub, sub_eq_zero]; exact h
    have : u = 0 := hb.1 (by simp [hu, hq0])
    rw [this, map_zero, eq_comm, sub_eq_zero] at hu
    exact hj hu
  · obtain ⟨m, rfl⟩ := hp s
    obtain ⟨u, hu⟩ := hb.2 (q m)
    obtain ⟨x, hx⟩ : m - i u ∈ j.range := by rw [hjq, LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hu.symm
    have : p (i u) = 0 := LinearMap.mem_ker.1 (hip ▸ i.mem_range_self u)
    exact ⟨x, by simp [hx, this]⟩
