import OMAStatements.S_mse_4781908

open OMA.S_mse_4781908

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hcard⟩
    let A : Finset (V × Bool) := S.image (fun v => (v, false))
    let B : Finset (V × Bool) := S.image (fun v => (v, true))
    have hdom : ∀ (c : Bool), dominates (doubled G) (S.image (fun v => (v, c))) := by
      intro c ⟨v, b⟩
      obtain ⟨u, huS, huv⟩ := hS v
      refine ⟨(u, c), Finset.mem_image.mpr ⟨u, huS, rfl⟩, ?_⟩
      rcases huv with rfl | hadj
      · by_cases hcb : c = b
        · left; subst hcb; rfl
        · right; exact Or.inr ⟨rfl, hcb⟩
      · right; exact Or.inl hadj
    have hdisj : A ∩ B = ∅ := by
      ext ⟨v, b⟩
      cases b <;> simp [A, B]
    have hA : A.card ≤ k := le_trans Finset.card_image_le hcard
    have hB : B.card ≤ k := le_trans Finset.card_image_le hcard
    refine ⟨A, B, hdom false, hdom true, ?_⟩
    rw [hdisj, Finset.card_empty]
    omega
  · rintro ⟨A, B, hA, hB, hcard⟩
    have hproj : ∀ C : Finset (V × Bool), dominates (doubled G) C →
        dominates G (C.image Prod.fst) := by
      intro C hC v
      obtain ⟨⟨u, b⟩, huC, huv⟩ := hC (v, false)
      refine ⟨u, Finset.mem_image.mpr ⟨(u, b), huC, rfl⟩, ?_⟩
      rcases huv with heq | (hadj | ⟨heq, _⟩)
      · left; exact congrArg Prod.fst heq
      · right; exact hadj
      · left; exact heq
    have hcA : (A.image Prod.fst).card ≤ A.card := Finset.card_image_le
    have hcB : (B.image Prod.fst).card ≤ B.card := Finset.card_image_le
    by_cases hle : (A.image Prod.fst).card ≤ k
    · exact ⟨A.image Prod.fst, hproj A hA, hle⟩
    · exact ⟨B.image Prod.fst, hproj B hB, by omega⟩
