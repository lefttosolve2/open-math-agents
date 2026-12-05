import OMAStatements.S_arxiv_2410_18776

namespace OMA.P_arxiv_2410_18776

open OMA.S_arxiv_2410_18776
open Set

theorem solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L _ _ hKconv hLconv y hy z hz
  have hrad : radial (K ×ˢ L) (y, z) = radial K y ×ˢ radial L z := by
    ext ⟨u, v⟩
    simp only [radial, mem_prod, mem_setOf_eq]
    constructor
    · rintro ⟨⟨y', z'⟩, ⟨hy', hz'⟩, r, hr, hEq⟩
      simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk.injEq] at hEq
      exact ⟨⟨y', hy', r, hr, hEq.1⟩, ⟨z', hz', r, hr, hEq.2⟩⟩
    · rintro ⟨⟨y₁, hy₁, r₁, hr₁, rfl⟩, ⟨z₁, hz₁, r₂, hr₂, rfl⟩⟩
      let r : ℝ := max r₁ r₂ + 1
      have hr : 0 < r := by
        have : 0 ≤ max r₁ r₂ := le_trans hr₁ (le_max_left r₁ r₂)
        dsimp [r]; linarith
      have hr1_le : r₁ / r ≤ 1 := by
        rw [div_le_one hr]
        have : r₁ ≤ max r₁ r₂ := le_max_left r₁ r₂
        dsimp [r]; linarith
      have hr2_le : r₂ / r ≤ 1 := by
        rw [div_le_one hr]
        have : r₂ ≤ max r₁ r₂ := le_max_right r₁ r₂
        dsimp [r]; linarith
      let y' : Y := (1 - r₁ / r) • y + (r₁ / r) • y₁
      let z' : Z := (1 - r₂ / r) • z + (r₂ / r) • z₁
      have hy' : y' ∈ K := hKconv hy hy₁ (by linarith) (div_nonneg hr₁ hr.le) (by ring)
      have hz' : z' ∈ L := hLconv hz hz₁ (by linarith) (div_nonneg hr₂ hr.le) (by ring)
      refine ⟨(y', z'), ⟨hy', hz'⟩, r, hr.le, ?_⟩
      ext
      · change r₁ • (y₁ - y) = r • (y' - y)
        have hsub : y' - y = (r₁ / r) • (y₁ - y) := by
          dsimp [y']
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [hsub, smul_smul, mul_div_cancel₀ r₁ hr.ne']
      · change r₂ • (z₁ - z) = r • (z' - z)
        have hsub : z' - z = (r₂ / r) • (z₁ - z) := by
          dsimp [z']
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [hsub, smul_smul, mul_div_cancel₀ r₂ hr.ne']
  refine ⟨hrad, by rw [hrad, closure_prod_eq], ?_⟩
  intro μ
  simp only [normal, mem_setOf_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  constructor
  · intro h
    refine ⟨fun y' hy' => ?_, fun z' hz' => ?_⟩
    · simpa using h (y', z) ⟨hy', hz⟩
    · simpa using h (y, z') ⟨hy, hz'⟩
  · rintro ⟨h1, h2⟩ ⟨y', z'⟩ ⟨hy', hz'⟩
    have hsplit : ((y', z') - (y, z) : Y × Z) = (y' - y, 0) + (0, z' - z) := by
      ext <;> simp
    rw [hsplit, map_add]
    linarith [h1 y' hy', h2 z' hz']

end OMA.P_arxiv_2410_18776

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main :=
  OMA.P_arxiv_2410_18776.solution
