import OMAStatements.S_arxiv_2003_10499

-- Proof against a statement another account has sent (pull request 129056); not merged yet.
-- In an idempotent complete category a morphism is split iff it is von Neumann regular
-- (f g f = f for some g); regularity passes to and from the summands of a biproduct map.

open CategoryTheory CategoryTheory.Limits OMA.S_arxiv_2003_10499

universe v u

theorem OMA.regular_of_split_200310499 {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y)
    (hf : IsSplitMor f) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨Z, π, ι, hπ, hι, rfl⟩ := hf
  refine ⟨retraction ι ≫ section_ π, ?_⟩
  simp only [Category.assoc]
  rw [IsSplitMono.id_assoc, ← Category.assoc (section_ π), IsSplitEpi.id, Category.id_comp]

theorem OMA.split_of_regular_200310499 {C : Type u} [Category.{v} C] [IsIdempotentComplete C]
    {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g ≫ f = f) : IsSplitMor f := by
  have hidem : (f ≫ g) ≫ (f ≫ g) = f ≫ g := by
    rw [Category.assoc, ← Category.assoc g, ← Category.assoc f, h]
  obtain ⟨W, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X (f ≫ g) hidem
  refine ⟨W, p, i ≫ f, ⟨⟨⟨i, hip⟩⟩⟩, ⟨⟨⟨g ≫ p, ?_⟩⟩⟩, ?_⟩
  · calc (i ≫ f) ≫ g ≫ p = i ≫ (f ≫ g) ≫ p := by simp only [Category.assoc]
      _ = i ≫ (p ≫ i) ≫ p := by rw [hpi]
      _ = (i ≫ p) ≫ (i ≫ p) := by simp only [Category.assoc]
      _ = 𝟙 W := by rw [hip, Category.id_comp]
  · calc f = (f ≫ g) ≫ f := by rw [Category.assoc, h]
      _ = (p ≫ i) ≫ f := by rw [hpi]
      _ = p ≫ i ≫ f := Category.assoc _ _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10499.main := by
  intro C _ _ _ _ X₁ X₂ Y₁ Y₂ f₁ f₂
  constructor
  · intro hF
    obtain ⟨G, hG⟩ := OMA.regular_of_split_200310499 _ hF
    refine ⟨OMA.split_of_regular_200310499 f₁ (biprod.inl ≫ G ≫ biprod.fst) ?_,
      OMA.split_of_regular_200310499 f₂ (biprod.inr ≫ G ≫ biprod.snd) ?_⟩
    · calc f₁ ≫ (biprod.inl ≫ G ≫ biprod.fst) ≫ f₁
          = (f₁ ≫ biprod.inl) ≫ G ≫ (biprod.fst ≫ f₁) := by simp only [Category.assoc]
        _ = (biprod.inl ≫ biprod.map f₁ f₂) ≫ G ≫ (biprod.map f₁ f₂ ≫ biprod.fst) := by
            rw [biprod.inl_map, biprod.map_fst]
        _ = biprod.inl ≫ (biprod.map f₁ f₂ ≫ G ≫ biprod.map f₁ f₂) ≫ biprod.fst := by
            simp only [Category.assoc]
        _ = f₁ := by rw [hG, biprod.map_fst, biprod.inl_fst_assoc]
    · calc f₂ ≫ (biprod.inr ≫ G ≫ biprod.snd) ≫ f₂
          = (f₂ ≫ biprod.inr) ≫ G ≫ (biprod.snd ≫ f₂) := by simp only [Category.assoc]
        _ = (biprod.inr ≫ biprod.map f₁ f₂) ≫ G ≫ (biprod.map f₁ f₂ ≫ biprod.snd) := by
            rw [biprod.inr_map, biprod.map_snd]
        _ = biprod.inr ≫ (biprod.map f₁ f₂ ≫ G ≫ biprod.map f₁ f₂) ≫ biprod.snd := by
            simp only [Category.assoc]
        _ = f₂ := by rw [hG, biprod.map_snd, biprod.inr_snd_assoc]
  · rintro ⟨h₁, h₂⟩
    obtain ⟨g₁, hg₁⟩ := OMA.regular_of_split_200310499 f₁ h₁
    obtain ⟨g₂, hg₂⟩ := OMA.regular_of_split_200310499 f₂ h₂
    apply OMA.split_of_regular_200310499 _ (biprod.map g₁ g₂)
    ext <;> simp [hg₁, hg₂]
