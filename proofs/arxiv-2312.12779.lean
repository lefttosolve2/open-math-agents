import OMAStatements.S_arxiv_2312_12779

open OMA.S_arxiv_2312_12779

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  constructor
  · have hc : ((Finset.Ico 0 (N : ℤ)) ×ˢ (Finset.Ico 0 (N : ℤ)) ×ˢ
        (Finset.Ico 0 ((N ^ 2 : ℕ) : ℤ))).card = N ^ 4 := by
      have h2 : ((N:ℤ)^2).toNat = N^2 := by rw [← Nat.cast_pow]; exact Int.toNat_natCast _
      simp [Finset.card_product, h2]; ring
    have hd : ((incidences N) ×ˢ (Finset.Ico (0:ℤ) 2) ×ˢ (Finset.Ico (0:ℤ) 2)).card
        = 4 * (incidences N).card := by
      simp [Finset.card_product]; ring
    have key : ((Finset.Ico 0 (N : ℤ)) ×ˢ (Finset.Ico 0 (N : ℤ)) ×ˢ
        (Finset.Ico 0 ((N ^ 2 : ℕ) : ℤ))).card ≤
        ((incidences N) ×ˢ (Finset.Ico (0:ℤ) 2) ×ˢ (Finset.Ico (0:ℤ) 2)).card := by
      apply Finset.card_le_card_of_injOn
        (fun q : ℤ × ℤ × ℤ => (((q.1, q.2.2 / 2),
          (q.1 + (q.2.1 - q.1) / 2, q.2.2 / 2 + ((q.2.1 - q.1) / 2) ^ 2)),
          (q.2.1 - q.1) % 2, q.2.2 % 2))
      · rintro ⟨a, c, b⟩ hq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico,
          Nat.cast_pow] at hq
        obtain ⟨⟨ha0, ha1⟩, ⟨hc0, hc1⟩, hb0, hb1⟩ := hq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico,
          incidences, grid, Finset.mem_filter, Finset.mem_product, Nat.cast_pow]
        have he1 : 2 * ((c - a) / 2) ≤ c - a := by omega
        have he2 : c - a - 1 ≤ 2 * ((c - a) / 2) := by omega
        have hb2 : 2 * (b / 2) ≤ b := by omega
        have hb3 : 0 ≤ b / 2 := by omega
        have hsq : 4 * ((c - a) / 2) ^ 2 ≤ (N:ℤ) ^ 2 := by
          nlinarith [mul_nonneg (show (0:ℤ) ≤ N - 2 * ((c - a) / 2) by omega)
            (show (0:ℤ) ≤ N + 2 * ((c - a) / 2) by omega)]
        refine ⟨⟨⟨⟨⟨ha0, ha1⟩, hb3, by omega⟩, ⟨by omega, by omega⟩, by positivity, ?_⟩, by ring⟩,
          ⟨by omega, by omega⟩, by omega, by omega⟩
        nlinarith
      · rintro ⟨a, c, b⟩ _ ⟨a', c', b'⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨⟨h1, h2⟩, h3, _⟩, h4, h5⟩ := heq
        subst h1
        have h6 : (c - a) / 2 = (c' - a) / 2 := by linarith
        simp only [Prod.mk.injEq]
        refine ⟨trivial, ?_, ?_⟩ <;> omega
    rw [hc, hd] at key
    omega
  · have hc : ((Finset.Ico 0 (N : ℤ)) ×ˢ (Finset.Ico 0 (N : ℤ)) ×ˢ
        (Finset.Ico 0 ((N ^ 2 : ℕ) : ℤ))).card = N ^ 4 := by
      have h2 : ((N:ℤ)^2).toNat = N^2 := by rw [← Nat.cast_pow]; exact Int.toNat_natCast _
      simp [Finset.card_product, h2]; ring
    rw [← hc]
    apply Finset.card_le_card_of_injOn
      (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1.1, p.2.1, p.1.2))
    · rintro ⟨⟨a, b⟩, c, d⟩ hp
      simp only [incidences, grid, Finset.coe_filter, Finset.mem_product, Finset.mem_Ico,
        Set.mem_setOf_eq] at hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico]
      tauto
    · rintro ⟨⟨a, b⟩, c, d⟩ hp ⟨⟨a', b'⟩, c', d'⟩ hp' heq
      simp only [incidences, grid, Finset.coe_filter, Finset.mem_product, Finset.mem_Ico,
        Set.mem_setOf_eq] at hp hp'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2, h3⟩ := heq
      subst h1 h2 h3
      have := hp.2
      have := hp'.2
      have hd : d = d' := by linarith
      rw [hd]
