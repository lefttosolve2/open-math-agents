import OMAStatements.S_mse_4781908

open OMA.S_mse_4781908

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hdom, hcard⟩
    let A : Finset (V × Bool) := S.image (fun v => (v, true))
    let B : Finset (V × Bool) := S.image (fun v => (v, false))
    refine ⟨A, B, ?_, ?_, ?_⟩
    · rintro ⟨v, b⟩
      obtain ⟨u, huS, huv⟩ := hdom v
      refine ⟨(u, true), Finset.mem_image_of_mem _ huS, ?_⟩
      cases b with
      | true =>
        rcases huv with rfl | hadj
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hadj)
      | false =>
        rcases huv with rfl | hadj
        · exact Or.inr (Or.inr ⟨rfl, Bool.noConfusion⟩)
        · exact Or.inr (Or.inl hadj)
    · rintro ⟨v, b⟩
      obtain ⟨u, huS, huv⟩ := hdom v
      refine ⟨(u, false), Finset.mem_image_of_mem _ huS, ?_⟩
      cases b with
      | false =>
        rcases huv with rfl | hadj
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hadj)
      | true =>
        rcases huv with rfl | hadj
        · exact Or.inr (Or.inr ⟨rfl, Bool.noConfusion⟩)
        · exact Or.inr (Or.inl hadj)
    · have hinter : A ∩ B = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
        rintro ⟨v, b⟩ hA hB
        simp only [A, Finset.mem_image, Prod.mk.injEq] at hA
        simp only [B, Finset.mem_image, Prod.mk.injEq] at hB
        rcases hA with ⟨u, _, _, rfl⟩
        rcases hB with ⟨w, _, _, hw⟩
        exact Bool.noConfusion hw
      have hA : A.card ≤ S.card := Finset.card_image_le
      have hB : B.card ≤ S.card := Finset.card_image_le
      rw [hinter, Finset.card_empty]
      omega
  · rintro ⟨A, B, hA, hB, hcard⟩
    let SA : Finset V := A.image Prod.fst
    let SB : Finset V := B.image Prod.fst
    have hdomA : dominates G SA := by
      intro v
      obtain ⟨⟨u, b⟩, huA, huv⟩ := hA (v, true)
      refine ⟨u, Finset.mem_image_of_mem _ huA, ?_⟩
      rcases huv with heq | hadj
      · exact Or.inl (congrArg Prod.fst heq)
      · rcases hadj with hadj | ⟨heq, _⟩
        · exact Or.inr hadj
        · exact Or.inl heq
    have hdomB : dominates G SB := by
      intro v
      obtain ⟨⟨u, b⟩, huB, huv⟩ := hB (v, true)
      refine ⟨u, Finset.mem_image_of_mem _ huB, ?_⟩
      rcases huv with heq | hadj
      · exact Or.inl (congrArg Prod.fst heq)
      · rcases hadj with hadj | ⟨heq, _⟩
        · exact Or.inr hadj
        · exact Or.inl heq
    have hSA : SA.card ≤ A.card := Finset.card_image_le
    have hSB : SB.card ≤ B.card := Finset.card_image_le
    by_cases h : SA.card ≤ k
    · exact ⟨SA, hdomA, h⟩
    · exact ⟨SB, hdomB, by omega⟩
