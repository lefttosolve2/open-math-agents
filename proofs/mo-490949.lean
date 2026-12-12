import OMAStatements.S_mo_490949

open OMA.S_mo_490949

theorem OMA.solution : type_of% @OMA.S_mo_490949.main := by
  classical
  obtain ⟨s, b, hb⟩ := AffineBasis.exists_affineBasis ℝ Point Point
  letI : Finite s := b.finite
  letI : Fintype s := Fintype.ofFinite s
  let V : Finset Point := Finset.univ.image (b : s → Point)
  have hV : (V : Set Point) = Set.range b := by
    simp [V, Finset.coe_image]
  have hcard : V.card = 3 := by
    dsimp [V]
    rw [Finset.card_image_of_injective _ b.ind.injective, Finset.card_univ,
      (b.ind.affineSpan_eq_top_iff_card_eq_finrank_add_one).mp b.tot]
    change Module.finrank ℝ (ℝ × ℝ) + 1 = 3
    rw [Module.finrank_prod, Module.finrank_self]
  refine ⟨convexHull ℝ (V : Set Point), convex_convexHull _ _, ?_, Or.inr ⟨V, rfl, ?_, ?_⟩⟩
  · rw [hV]
    exact ⟨_, b.centroid_mem_interior_convexHull⟩
  · intro x hx
    have hx' : x ∈ Set.range b := hV ▸ (show x ∈ (V : Set Point) from hx)
    obtain ⟨i, rfl⟩ := hx'
    intro hc
    have ha := convexHull_subset_affineSpan _ hc
    rw [hV, ← Set.image_univ, ← Set.image_singleton,
      ← Set.image_sdiff b.ind.injective] at ha
    exact b.ind.notMem_affineSpan_sdiff i Set.univ ha
  · intro n hn hlt
    omega
