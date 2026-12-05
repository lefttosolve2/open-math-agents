import OMAStatements.S_arxiv_2312_12779

open OMA.S_arxiv_2312_12779

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_12779.main := by
  intro N
  constructor
  · by_cases hN : N = 0
    · subst hN; simp
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
      set A : ℕ := (N + 1) / 2
      set B : ℕ := (N ^ 2 + 1) / 2
      let S : Finset ((ℤ × ℤ) × ℤ) :=
        ((Finset.Ico 0 (A : ℤ)) ×ˢ (Finset.Ico 0 (A : ℤ))) ×ˢ (Finset.Ico 0 (B : ℤ))
      let f : ((ℤ × ℤ) × ℤ) → ((ℤ × ℤ) × (ℤ × ℤ)) :=
        fun t => ((t.1.1, t.2), (t.1.2, t.2 + (t.1.2 - t.1.1) ^ 2))
      have hcard_le : S.card ≤ (incidences N).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro t ht
          rcases Finset.mem_product.1 ht with ⟨ht1, ht2⟩
          rcases Finset.mem_product.1 ht1 with ⟨ht11, ht12⟩
          rcases Finset.mem_Ico.1 ht11 with ⟨hx1_0, hx1_A⟩
          rcases Finset.mem_Ico.1 ht12 with ⟨hx2_0, hx2_A⟩
          rcases Finset.mem_Ico.1 ht2 with ⟨hy1_0, hy1_B⟩
          have hA_le_N : (A : ℤ) ≤ (N : ℤ) := by
            have : (N + 1) / 2 ≤ N := by omega
            exact_mod_cast this
          have hB_le_N2 : (B : ℤ) ≤ ((N ^ 2 : ℕ) : ℤ) := by
            have hN2 : 1 ≤ N ^ 2 := by nlinarith
            have : (N ^ 2 + 1) / 2 ≤ N ^ 2 := by omega
            exact_mod_cast this
          have hsq_nonneg : 0 ≤ (t.1.2 - t.1.1) ^ 2 := sq_nonneg _
          have hdx_bound : |t.1.2 - t.1.1| ≤ (A : ℤ) - 1 := by
            rw [abs_le]; constructor <;> omega
          have hdx2 : (t.1.2 - t.1.1) ^ 2 ≤ ((A : ℤ) - 1) ^ 2 := by
            rcases abs_le.1 hdx_bound with ⟨hlo, hhi⟩
            nlinarith
          have h2A : 2 * ((A : ℤ) - 1) ≤ (N : ℤ) - 1 := by
            have : 2 * A ≤ N + 1 := Nat.mul_div_le (N + 1) 2
            omega
          have h2B : 2 * ((B : ℤ) - 1) ≤ ((N ^ 2 : ℕ) : ℤ) - 1 := by
            have : 2 * B ≤ N ^ 2 + 1 := Nat.mul_div_le (N ^ 2 + 1) 2
            omega
          have h4dx : 4 * ((A : ℤ) - 1) ^ 2 ≤ ((N : ℤ) - 1) ^ 2 := by
            nlinarith
          have hy2_lt : t.2 + (t.1.2 - t.1.1) ^ 2 < ((N ^ 2 : ℕ) : ℤ) := by
            have hN2cast : ((N ^ 2 : ℕ) : ℤ) = (N : ℤ) ^ 2 := by push_cast; ring
            rw [hN2cast] at h2B ⊢
            nlinarith
          refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨hx1_0, lt_of_lt_of_le hx1_A hA_le_N⟩, Finset.mem_Ico.2 ⟨hy1_0, lt_of_lt_of_le hy1_B hB_le_N2⟩⟩, Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨hx2_0, lt_of_lt_of_le hx2_A hA_le_N⟩, Finset.mem_Ico.2 ⟨by linarith, hy2_lt⟩⟩⟩, ?_⟩
          dsimp only [f]; ring
        · intro t1 _ t2 _ hEq
          simp only [f, Prod.mk.injEq] at hEq
          rcases hEq with ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩
          ext <;> assumption
      have hScard : S.card = A * A * B := by
        simp [S, Finset.card_product, Int.card_Ico]
      have h2A : N ≤ 2 * A := by omega
      have h2B : N ^ 2 ≤ 2 * B := by omega
      have hmul : N ^ 4 ≤ 8 * (A * A * B) := by
        calc
          N ^ 4 = N * N * N ^ 2 := by ring
          _ ≤ (2 * A) * (2 * A) * (2 * B) := by gcongr
          _ = 8 * (A * A * B) := by ring
      omega
  · let T : Finset ((ℤ × ℤ) × ℤ) :=
      (grid N) ×ˢ (Finset.Ico 0 (N : ℤ))
    let g : ((ℤ × ℤ) × (ℤ × ℤ)) → ((ℤ × ℤ) × ℤ) := fun p => (p.1, p.2.1)
    have hcard_le : (incidences N).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.1 hp).1
        rcases Finset.mem_product.1 hp' with ⟨hp1, hp2⟩
        exact Finset.mem_product.2 ⟨hp1, (Finset.mem_product.1 hp2).1⟩
      · intro p1 hp1 p2 hp2 hEq
        have hp1 := Finset.mem_filter.1 hp1
        have hp2 := Finset.mem_filter.1 hp2
        simp only [g, Prod.mk.injEq] at hEq
        rcases hEq with ⟨h1, h21⟩
        have h22 : p1.2.2 = p2.2.2 := by
          have e1 := hp1.2
          have e2 := hp2.2
          rw [h1, h21] at e1
          linarith
        ext
        · exact congrArg Prod.fst h1
        · exact congrArg Prod.snd h1
        · exact h21
        · exact h22
    have hTcard : T.card = N ^ 4 := by
      have h1 : (Finset.Ico (0 : ℤ) (N : ℤ)).card = N := by simp
      have h2 : (Finset.Ico (0 : ℤ) ((N ^ 2 : ℕ) : ℤ)).card = N ^ 2 := by
        rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
      simp only [T, grid, Finset.card_product, h1, h2]
      ring
    omega

