import OMAStatements.S_arxiv_2410_18776

open OMA.S_arxiv_2410_18776 Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L _ _ hK hL y hy z hz
  have hrad : radial (K ×ˢ L) (y, z) = radial K y ×ˢ radial L z := by
    ext ⟨v, w⟩
    simp only [radial, mem_prod, mem_setOf_eq, Prod.exists]
    constructor
    · rintro ⟨y', z', ⟨hy', hz'⟩, r, hr, hv⟩
      simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk.injEq] at hv
      exact ⟨⟨y', hy', r, hr, hv.1⟩, ⟨z', hz', r, hr, hv.2⟩⟩
    · rintro ⟨⟨y1, hy1, r1, hr1, rfl⟩, ⟨z1, hz1, r2, hr2, rfl⟩⟩
      set R := max r1 r2
      by_cases hR : R = 0
      · have h1 : r1 = 0 := le_antisymm (hR ▸ le_max_left r1 r2) hr1
        have h2 : r2 = 0 := le_antisymm (hR ▸ le_max_right r1 r2) hr2
        refine ⟨y, z, ⟨hy, hz⟩, 0, le_rfl, ?_⟩
        simp [h1, h2]
      · have hRpos : 0 < R := lt_of_le_of_ne (le_trans hr1 (le_max_left _ _)) (Ne.symm hR)
        have hc1 : r1 / R ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hr1 hRpos.le, (div_le_one hRpos).2 (le_max_left _ _)⟩
        have hc2 : r2 / R ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hr2 hRpos.le, (div_le_one hRpos).2 (le_max_right _ _)⟩
        have hy2 : y + (r1 / R) • (y1 - y) ∈ K := by
          have := hK.add_smul_sub_mem hy hy1 hc1
          exact this
        have hz2 : z + (r2 / R) • (z1 - z) ∈ L := hL.add_smul_sub_mem hz hz1 hc2
        refine ⟨_, _, ⟨hy2, hz2⟩, R, hRpos.le, ?_⟩
        simp only [Prod.mk_sub_mk, Prod.smul_mk, add_sub_cancel_left, smul_smul,
          mul_div_cancel₀ _ hR]
  refine ⟨hrad, by rw [hrad, closure_prod_eq], fun μ => ?_⟩
  simp only [normal, mem_setOf_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  constructor
  · intro h
    refine ⟨fun y' hy' => ?_, fun z' hz' => ?_⟩
    · have := h (y', z) ⟨hy', hz⟩
      simpa using this
    · have := h (y, z') ⟨hy, hz'⟩
      simpa using this
  · rintro ⟨h1, h2⟩ ⟨y', z'⟩ ⟨hy', hz'⟩
    have e : ((y', z') - (y, z) : Y × Z) = (y' - y, 0) + (0, z' - z) := by simp
    rw [e, map_add]
    linarith [h1 y' hy', h2 z' hz']
