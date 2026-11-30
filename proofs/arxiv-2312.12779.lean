import OMAStatements.S_arxiv_2312_12779

open OMA.S_arxiv_2312_12779

private noncomputable def triples (m h : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Ico 0 (m : ℤ)) ×ˢ ((Finset.Ico 0 (m : ℤ)) ×ˢ (Finset.Ico 0 (h : ℤ)))

private lemma cardTriples (m h : ℕ) : (triples m h).card = m * m * h := by
  simp [triples, Int.card_Ico, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  let M := (N + 1) / 2
  let H := (N ^ 2 + 1) / 2
  have hM : M ≤ N := by dsimp [M]; omega
  have hM' : 2 * (M : ℤ) ≤ (N : ℤ) + 1 := by dsimp [M]; omega
  have hH' : 2 * (H : ℤ) ≤ ((N ^ 2 : ℕ) : ℤ) + 1 := by dsimp [H]; omega
  have hcast : ((N ^ 2 : ℕ) : ℤ) = (N : ℤ) ^ 2 := Nat.cast_pow N 2
  have hlower : (triples M H).card ≤ (incidences N).card := by
    let embed (p : ℤ × ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
      ((p.1, p.2.2), (p.2.1, p.2.2 + (p.2.1 - p.1) ^ 2))
    apply Finset.card_le_card_of_injOn embed
    · rintro ⟨a, b, y⟩ hp
      simp only [Finset.mem_coe, triples, Finset.mem_product, Finset.mem_Ico] at hp
      rcases hp with ⟨⟨ha0, ha⟩, ⟨hb0, hb⟩, hy0, hy⟩
      have hd : (2 * (b - a)) ^ 2 ≤ (N : ℤ) ^ 2 := by
        apply sq_le_sq' <;> omega
      have hyHalf : 2 * y + 1 ≤ ((N ^ 2 : ℕ) : ℤ) := by omega
      have hy' : y + (b - a) ^ 2 < ((N ^ 2 : ℕ) : ℤ) := by
        rw [hcast] at hyHalf ⊢
        nlinarith [sq_nonneg (N : ℤ)]
      simp only [embed, Finset.mem_coe, incidences, grid, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Ico]
      refine ⟨⟨⟨⟨ha0, by omega⟩, ⟨hy0, ?_⟩⟩,
        ⟨⟨hb0, by omega⟩, ⟨add_nonneg hy0 (sq_nonneg _), hy'⟩⟩⟩, by ring⟩
      linarith [sq_nonneg (b - a)]
    · rintro ⟨a, b, y⟩ _ ⟨a', b', y'⟩ _ h
      simp [embed, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, _⟩ := h
      rfl
  have hupper : (incidences N).card ≤ (triples N (N ^ 2)).card := by
    let project (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ × ℤ := (p.1.1, p.2.1, p.1.2)
    apply Finset.card_le_card_of_injOn project
    · rintro ⟨⟨a, y⟩, ⟨b, z⟩⟩ hp
      simp only [Finset.mem_coe, incidences, grid, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Ico] at hp
      simpa [project, triples, Finset.mem_product, Finset.mem_Ico] using
        And.intro hp.1.1.1 (And.intro hp.1.2.1 hp.1.1.2)
    · rintro ⟨⟨a, y⟩, ⟨b, z⟩⟩ hp ⟨⟨a', y'⟩, ⟨b', z'⟩⟩ hp' h
      simp only [project, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Finset.mem_coe, incidences, Finset.mem_filter] at hp hp'
      have : z = z' := by linarith [hp.2, hp'.2]
      subst z'
      rfl
  have hMN : N ≤ 2 * M := by dsimp [M]; omega
  have hHN : N ^ 2 ≤ 2 * H := by dsimp [H]; omega
  rw [cardTriples] at hlower hupper
  constructor
  · calc
      N ^ 4 = N * N * N ^ 2 := by ring
      _ ≤ (2 * M) * (2 * M) * (2 * H) :=
        Nat.mul_le_mul (Nat.mul_le_mul hMN hMN) hHN
      _ = 8 * (M * M * H) := by ring
      _ ≤ 8 * (incidences N).card := Nat.mul_le_mul_left 8 hlower
  · calc
      (incidences N).card ≤ N * N * N ^ 2 := hupper
      _ = N ^ 4 := by ring
