import OMAStatements.S_arxiv_2312_12779

namespace OMA.P_arxiv_2312_12779

open OMA.S_arxiv_2312_12779

theorem solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  constructor
  · -- Lower bound: N^4 ≤ 8 * (incidences N).card!
    by_cases hN0 : N = 0
    · subst hN0; simp
    · let M : ℕ := (N + 1) / 2
      let L : ℕ := (N ^ 2 + 1) / 2
      -- Map (x1, y1, x2) ∈ Ico 0 M × Ico 0 L × Ico 0 M to ((x1, y1), (x2, y1 + (x2 - x1)^2)) ∈ incidences N!
      let box := (Finset.Ico (0 : ℤ) (M : ℤ)) ×ˢ (Finset.Ico (0 : ℤ) (L : ℤ)) ×ˢ
        (Finset.Ico (0 : ℤ) (M : ℤ))
      let f : ℤ × ℤ × ℤ → (ℤ × ℤ) × (ℤ × ℤ) :=
        fun t => ((t.1, t.2.1), (t.2.2, t.2.1 + (t.2.2 - t.1) ^ 2))
      have hf_inj : Set.InjOn f box := by
        intro a _ b _ hab
        have h1 : a.1 = b.1 := congrArg (fun p => p.1.1) hab
        have h2 : a.2.1 = b.2.1 := congrArg (fun p => p.1.2) hab
        have h3 : a.2.2 = b.2.2 := congrArg (fun p => p.2.1) hab
        exact Prod.ext h1 (Prod.ext h2 h3)
      have hf_mem : ∀ t ∈ box, f t ∈ incidences N := by
        intro t ht
        simp only [box, Finset.mem_product, Finset.mem_Ico] at ht
        rcases ht with ⟨⟨ht1_0, ht1_M⟩, ⟨ht2_0, ht2_L⟩, ⟨ht3_0, ht3_M⟩⟩
        have hM_le : (M : ℤ) ≤ (N : ℤ) := by dsimp only [M]; omega
        have hL_le : (L : ℤ) ≤ ((N ^ 2 : ℕ) : ℤ) := by
          have hL_nat : L ≤ N ^ 2 := by
            dsimp only [L]
            have : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N (Nat.pos_of_ne_zero hN0)
            omega
          exact_mod_cast hL_nat
        have hM_pos : 1 ≤ M := by dsimp only [M]; omega
        have hM1 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
        have hsq_bound : (t.2.2 - t.1) ^ 2 ≤ ((M - 1 : ℕ) : ℤ) ^ 2 := by
          have habs : |t.2.2 - t.1| ≤ ((M - 1 : ℕ) : ℤ) := by
            rw [hM1, abs_le]; constructor <;> omega
          nlinarith [sq_abs (t.2.2 - t.1)]
        have hy2_lt : t.2.1 + (t.2.2 - t.1) ^ 2 < ((N ^ 2 : ℕ) : ℤ) := by
          have h1 : 4 * (t.2.2 - t.1) ^ 2 ≤ 4 * ((M - 1 : ℕ) : ℤ) ^ 2 := by linarith
          have h2 : 2 * ((M - 1 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by dsimp only [M]; omega
          have h3 : 4 * ((M - 1 : ℕ) : ℤ) ^ 2 ≤ ((N : ℤ) - 1) ^ 2 := by nlinarith
          have h4 : 2 * t.2.1 ≤ ((N ^ 2 : ℕ) : ℤ) - 1 := by
            have hL2 : 2 * (L : ℤ) ≤ ((N ^ 2 : ℕ) : ℤ) + 1 := by dsimp only [L]; omega
            omega
          push_cast at h4 ⊢
          have h5 : (N : ℤ) ≥ 1 := by omega
          nlinarith
        simp only [incidences, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, f]
        refine ⟨⟨⟨⟨ht1_0, lt_of_lt_of_le ht1_M hM_le⟩, ⟨ht2_0, lt_of_lt_of_le ht2_L hL_le⟩⟩,
          ⟨⟨ht3_0, lt_of_lt_of_le ht3_M hM_le⟩, ⟨by nlinarith, hy2_lt⟩⟩⟩, ?_⟩
        ring
      have hcard_box : box.card = M * (L * M) := by
        simp [box, Finset.card_product, Int.card_Ico]
      have hcard_le : box.card ≤ (incidences N).card := by
        calc box.card = (box.image f).card := (Finset.card_image_of_injOn hf_inj).symm
          _ ≤ (incidences N).card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
      rw [hcard_box] at hcard_le
      have h2M : N ≤ 2 * M := by dsimp only [M]; omega
      have h2L : N ^ 2 ≤ 2 * L := by dsimp only [L]; omega
      have h8 : N ^ 4 ≤ 8 * (M * (L * M)) := by
        have h1 : N ^ 2 ≤ 4 * (M * M) := by nlinarith
        calc N ^ 4 = N ^ 2 * N ^ 2 := by ring
          _ ≤ (4 * (M * M)) * (2 * L) := Nat.mul_le_mul h1 h2L
          _ = 8 * (M * (L * M)) := by ring
      exact h8.trans (Nat.mul_le_mul_left 8 hcard_le)
  · -- Upper bound: (incidences N).card ≤ N^4 via injection (x1, y1, x2, y2) ↦ (x1, y1, x2)!
    let proj : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ × ℤ := fun p => (p.1.1, p.1.2, p.2.1)
    let target := (Finset.Ico (0 : ℤ) (N : ℤ)) ×ˢ (Finset.Ico (0 : ℤ) ((N ^ 2 : ℕ) : ℤ)) ×ˢ
      (Finset.Ico (0 : ℤ) (N : ℤ))
    have hinj : Set.InjOn proj (incidences N) := by
      intro a ha b hb hab
      have h1 : a.1.1 = b.1.1 := congrArg (fun t => t.1) hab
      have h2 : a.1.2 = b.1.2 := congrArg (fun t => t.2.1) hab
      have h3 : a.2.1 = b.2.1 := congrArg (fun t => t.2.2) hab
      have ha_eq : a.2.2 - a.1.2 = (a.2.1 - a.1.1) ^ 2 := (Finset.mem_filter.mp ha).2
      have hb_eq : b.2.2 - b.1.2 = (b.2.1 - b.1.1) ^ 2 := (Finset.mem_filter.mp hb).2
      have h4 : a.2.2 = b.2.2 := by rw [h1, h2, h3] at ha_eq; linarith
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
    have hsub : (incidences N).image proj ⊆ target := by
      rw [Finset.image_subset_iff]
      intro p hp
      simp only [incidences, grid, Finset.mem_filter, Finset.mem_product] at hp
      simp only [target, proj, Finset.mem_product]
      exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2.1⟩
    calc (incidences N).card = ((incidences N).image proj).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ target.card := Finset.card_le_card hsub
      _ = N ^ 4 := by
          simp only [target, Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]
          ring

end OMA.P_arxiv_2312_12779

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main :=
  OMA.P_arxiv_2312_12779.solution
