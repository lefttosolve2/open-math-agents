import OMAStatements.S_arxiv_2410_18776

open OMA.S_arxiv_2410_18776
open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L _ _ hK hL y hy z hz
  have hrad : radial (K ×ˢ L) (y, z) = radial K y ×ˢ radial L z := by
    ext ⟨v, w⟩
    simp only [radial, Set.mem_setOf_eq, Set.mem_prod]
    constructor
    · rintro ⟨⟨y', z'⟩, ⟨hy', hz'⟩, r, hr, hEq⟩
      have h1 : v = r • (y' - y) := congrArg Prod.fst hEq
      have h2 : w = r • (z' - z) := congrArg Prod.snd hEq
      exact ⟨⟨y', hy', r, hr, h1⟩, ⟨z', hz', r, hr, h2⟩⟩
    · rintro ⟨⟨y1, hy1, r1, hr1, hv⟩, ⟨z1, hz1, r2, hr2, hw⟩⟩
      set r : ℝ := max r1 r2 + 1
      have hr_pos : 0 < r := by
        have : 0 ≤ max r1 r2 := le_trans hr1 (le_max_left r1 r2)
        dsimp only [r]; linarith
      have hr1_le : r1 ≤ r := le_trans (le_max_left r1 r2) (by dsimp only [r]; linarith)
      have hr2_le : r2 ≤ r := le_trans (le_max_right r1 r2) (by dsimp only [r]; linarith)
      let y' : Y := (1 - r1 / r) • y + (r1 / r) • y1
      let z' : Z := (1 - r2 / r) • z + (r2 / r) • z1
      have hy' : y' ∈ K := hK hy hy1 (by rw [sub_nonneg, div_le_one hr_pos]; exact hr1_le)
        (div_nonneg hr1 hr_pos.le) (by ring)
      have hz' : z' ∈ L := hL hz hz1 (by rw [sub_nonneg, div_le_one hr_pos]; exact hr2_le)
        (div_nonneg hr2 hr_pos.le) (by ring)
      refine ⟨(y', z'), ⟨hy', hz'⟩, r, hr_pos.le, ?_⟩
      ext
      · change v = r • (y' - y)
        have hsub : y' - y = (r1 / r) • (y1 - y) := by
          dsimp only [y']
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [hv, hsub, smul_smul, mul_div_cancel₀ r1 hr_pos.ne']
      · change w = r • (z' - z)
        have hsub : z' - z = (r2 / r) • (z1 - z) := by
          dsimp only [z']
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [hw, hsub, smul_smul, mul_div_cancel₀ r2 hr_pos.ne']
  refine ⟨hrad, by rw [hrad, closure_prod_eq], fun μ => ?_⟩
  simp only [normal, Set.mem_setOf_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  constructor
  · intro hμ
    refine ⟨fun y' hy' => ?_, fun z' hz' => ?_⟩
    · have h := hμ (y', z) ⟨hy', hz⟩
      simpa [Prod.mk_sub_mk, sub_self] using h
    · have h := hμ (y, z') ⟨hy, hz'⟩
      simpa [Prod.mk_sub_mk, sub_self] using h
  · rintro ⟨h1, h2⟩ ⟨y', z'⟩ ⟨hy', hz'⟩
    have hsplit : ((y', z') - (y, z) : Y × Z) = (y' - y, 0) + (0, z' - z) := by
      ext <;> simp
    rw [hsplit, map_add]
    linarith [h1 y' hy', h2 z' hz']
