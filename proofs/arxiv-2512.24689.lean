import OMAStatements.S_arxiv_2512_24689

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24689.main := by
  intro F K _ _ _ _ _ f hf k
  classical
  have hsurj : Function.Surjective f := by
    obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
      by_contra h
      exact hf (LinearMap.ext fun y => by_contra fun hy => h ⟨y, hy⟩)
    intro c
    refine ⟨(c * (f y)⁻¹) • y, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  obtain ⟨x0, hx0⟩ := hsurj k
  have e : {x : K | f x = k} ≃ LinearMap.ker f :=
    { toFun := fun x => ⟨x.1 - x0, by
        have hx : f x.1 = k := x.2
        simp [LinearMap.mem_ker, map_sub, hx, hx0]⟩
      invFun := fun y => ⟨y.1 + x0, by
        have hy : f y.1 = 0 := y.2
        simp [map_add, hy, hx0]⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  congr 1
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h1
  omega
