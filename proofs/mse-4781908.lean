import OMAStatements.S_mse_4781908

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hcard⟩
    let A : Finset (V × Bool) := S.image (fun v => (v, false))
    let B : Finset (V × Bool) := S.image (fun v => (v, true))
    have hAcard : A.card ≤ S.card := Finset.card_image_le
    have hBcard : B.card ≤ S.card := Finset.card_image_le
    have hdisj : A ∩ B = ∅ := by
      ext ⟨v, b⟩
      simp only [A, B, Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨x, _, h1⟩ ⟨y, _, h2⟩
      have hb1 : false = b := (Prod.mk.inj h1).2
      have hb2 : true = b := (Prod.mk.inj h2).2
      exact Bool.false_ne_true (hb1.trans hb2.symm)
    have hdomA : OMA.S_mse_4781908.dominates (OMA.S_mse_4781908.doubled G) A := by
      intro ⟨v, b⟩
      obtain ⟨u, huS, huv⟩ := hS v
      refine ⟨(u, false), Finset.mem_image_of_mem _ huS, ?_⟩
      rcases huv with rfl | hadj
      · cases b
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, Bool.false_ne_true⟩)
      · exact Or.inr (Or.inl hadj)
    have hdomB : OMA.S_mse_4781908.dominates (OMA.S_mse_4781908.doubled G) B := by
      intro ⟨v, b⟩
      obtain ⟨u, huS, huv⟩ := hS v
      refine ⟨(u, true), Finset.mem_image_of_mem _ huS, ?_⟩
      rcases huv with rfl | hadj
      · cases b
        · exact Or.inr (Or.inr ⟨rfl, Bool.false_ne_true.symm⟩)
        · exact Or.inl rfl
      · exact Or.inr (Or.inl hadj)
    refine ⟨A, B, hdomA, hdomB, ?_⟩
    rw [hdisj, Finset.card_empty]
    omega
  · rintro ⟨A, B, hA, hB, hcard⟩
    have hdom_proj : ∀ X : Finset (V × Bool),
        OMA.S_mse_4781908.dominates (OMA.S_mse_4781908.doubled G) X →
        OMA.S_mse_4781908.dominates G (X.image Prod.fst) := by
      intro X hX v
      obtain ⟨⟨u, b⟩, huX, huv⟩ := hX (v, false)
      refine ⟨u, Finset.mem_image.mpr ⟨(u, b), huX, rfl⟩, ?_⟩
      rcases huv with heq | hadj
      · exact Or.inl (congrArg Prod.fst heq)
      · rcases hadj with hG | ⟨huv', _⟩
        · exact Or.inr hG
        · exact Or.inl huv'
    have hA1 : (A.image Prod.fst).card ≤ A.card := Finset.card_image_le
    have hB1 : (B.image Prod.fst).card ≤ B.card := Finset.card_image_le
    by_cases hle : (A.image Prod.fst).card ≤ k
    · exact ⟨A.image Prod.fst, hdom_proj A hA, hle⟩
    · exact ⟨B.image Prod.fst, hdom_proj B hB, by omega⟩
