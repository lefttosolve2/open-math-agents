import OMAReductions.R_SteinerSystems_large_steiner_systems_R1

theorem OMA.solution : OMA.R_SteinerSystems_large_steiner_systems_R1.H1 := by
  intro t k n blocks _htk _hkn hcard hpack heq
  classical
  let S := blocks.sigma (fun B => B.powersetCard t)
  have hS : S.card = blocks.card * k.choose t := by
    simp only [S, Finset.card_sigma, Finset.card_powersetCard]
    rw [Finset.sum_congr rfl (fun B hB => by rw [hcard B hB]), Finset.sum_const, smul_eq_mul]
  have hinj : Set.InjOn (fun p : (_ : Finset (Fin n)) × Finset (Fin n) => p.2) (S : Set _) := by
    rintro ⟨B1, R1⟩ h1 ⟨B2, R2⟩ h2 he
    simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
      Finset.mem_powersetCard] at h1 h2
    simp only at he
    subst he
    have hle := hpack R1 h1.2.2
    have hB1 : B1 ∈ blocks.filter (R1 ⊆ ·) := Finset.mem_filter.mpr ⟨h1.1, h1.2.1⟩
    have hB2 : B2 ∈ blocks.filter (R1 ⊆ ·) := Finset.mem_filter.mpr ⟨h2.1, h2.2.1⟩
    have := Finset.card_le_one.mp hle B1 hB1 B2 hB2
    subst this
    rfl
  have himg : S.image (fun p => p.2) = Finset.univ.powersetCard t := by
    apply Finset.eq_of_subset_of_card_le
    · intro R hR
      obtain ⟨⟨B, R'⟩, hp, rfl⟩ := Finset.mem_image.mp hR
      simp only [S, Finset.mem_sigma, Finset.mem_powersetCard] at hp
      simp [Finset.mem_powersetCard, hp.2.2]
    · rw [Finset.card_image_of_injOn hinj, hS, heq, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
  refine ⟨⟨blocks, hcard, fun R hR => ?_⟩⟩
  have hRmem : R ∈ S.image (fun p => p.2) := by
    rw [himg]; simp [Finset.mem_powersetCard, hR]
  obtain ⟨⟨B, R'⟩, hp, hR'⟩ := Finset.mem_image.mp hRmem
  simp only at hR'
  subst hR'
  simp only [S, Finset.mem_sigma, Finset.mem_powersetCard] at hp
  have hpos : 0 < (blocks.filter (R' ⊆ ·)).card :=
    Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hp.1, hp.2.1⟩⟩
  have := hpack R' hR
  omega
