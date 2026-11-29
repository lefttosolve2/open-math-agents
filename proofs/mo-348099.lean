import OMAStatements.S_mo_348099

/-!
# Splitting-independent isomorphism criterion for idempotent-intertwining morphisms

We prove that for two split idempotents `e₁ = r₁ ≫ s₁` (with `s₁ ≫ r₁ = 𝟙 B₁`) and
`e₂ = r₂ ≫ s₂` (with `s₂ ≫ r₂ = 𝟙 B₂`) and a morphism `f : A₁ ⟶ A₂` satisfying
`e₁ ≫ f = f ≫ e₂`, the induced morphism `s₁ ≫ f ≫ r₂ : B₁ ⟶ B₂` is an isomorphism
if and only if there exists `g : A₂ ⟶ A₁` with `f ≫ g = e₁` and `g ≫ f = e₂`.
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_348099.main := by
  intro C _ A₁ A₂ B₁ B₂ e₁ e₂ f r₁ s₁ r₂ s₂ hf hr₁ hs₁ hr₂ hs₂
  have hfr₂ : f ≫ r₂ = r₁ ≫ s₁ ≫ f ≫ r₂ := by
    calc f ≫ r₂ = f ≫ r₂ ≫ 𝟙 B₂ := by simp
      _ = f ≫ r₂ ≫ s₂ ≫ r₂ := by rw [← hs₂]
      _ = f ≫ (r₂ ≫ s₂) ≫ r₂ := by simp only [Category.assoc]
      _ = (f ≫ e₂) ≫ r₂ := by rw [hr₂, Category.assoc]
      _ = (e₁ ≫ f) ≫ r₂ := by rw [hf]
      _ = r₁ ≫ s₁ ≫ f ≫ r₂ := by rw [← hr₁]; simp only [Category.assoc]
  have hs₁f : s₁ ≫ f = (s₁ ≫ f ≫ r₂) ≫ s₂ := by
    calc s₁ ≫ f = 𝟙 B₁ ≫ s₁ ≫ f := by simp
      _ = (s₁ ≫ r₁) ≫ s₁ ≫ f := by rw [← hs₁]
      _ = s₁ ≫ (r₁ ≫ s₁) ≫ f := by simp only [Category.assoc]
      _ = s₁ ≫ e₁ ≫ f := by rw [hr₁]
      _ = s₁ ≫ f ≫ e₂ := by rw [hf]
      _ = (s₁ ≫ f ≫ r₂) ≫ s₂ := by rw [← hr₂]; simp only [Category.assoc]
  constructor
  · intro h_iso
    let h : B₂ ⟶ B₁ := inv (s₁ ≫ f ≫ r₂)
    have hh₁ : (s₁ ≫ f ≫ r₂) ≫ h = 𝟙 B₁ := IsIso.hom_inv_id (s₁ ≫ f ≫ r₂)
    have hh₂ : h ≫ (s₁ ≫ f ≫ r₂) = 𝟙 B₂ := IsIso.inv_hom_id (s₁ ≫ f ≫ r₂)
    refine ⟨r₂ ≫ h ≫ s₁, ?_, ?_⟩
    · calc f ≫ r₂ ≫ h ≫ s₁
          = (f ≫ r₂) ≫ h ≫ s₁ := by simp only [Category.assoc]
        _ = (r₁ ≫ s₁ ≫ f ≫ r₂) ≫ h ≫ s₁ := congrArg (· ≫ h ≫ s₁) hfr₂
        _ = r₁ ≫ ((s₁ ≫ f ≫ r₂) ≫ h) ≫ s₁ := by simp only [Category.assoc]
        _ = r₁ ≫ 𝟙 B₁ ≫ s₁ := by rw [hh₁]
        _ = e₁ := by simp [hr₁]
    · calc (r₂ ≫ h ≫ s₁) ≫ f
          = r₂ ≫ h ≫ (s₁ ≫ f) := by simp only [Category.assoc]
        _ = r₂ ≫ h ≫ (s₁ ≫ f ≫ r₂) ≫ s₂ := by rw [hs₁f]
        _ = r₂ ≫ (h ≫ (s₁ ≫ f ≫ r₂)) ≫ s₂ := by simp only [Category.assoc]
        _ = r₂ ≫ 𝟙 B₂ ≫ s₂ := by rw [hh₂]
        _ = e₂ := by simp [hr₂]
  · rintro ⟨g, hfg, hgf⟩
    refine ⟨⟨s₂ ≫ g ≫ r₁, ?_, ?_⟩⟩
    · calc (s₁ ≫ f ≫ r₂) ≫ (s₂ ≫ g ≫ r₁)
          = s₁ ≫ f ≫ (r₂ ≫ s₂) ≫ g ≫ r₁ := by simp only [Category.assoc]
        _ = s₁ ≫ (f ≫ e₂) ≫ g ≫ r₁ := by rw [hr₂]; simp only [Category.assoc]
        _ = s₁ ≫ e₁ ≫ (f ≫ g) ≫ r₁ := by rw [← hf]; simp only [Category.assoc]
        _ = s₁ ≫ (r₁ ≫ s₁) ≫ (r₁ ≫ s₁) ≫ r₁ := by rw [hfg, ← hr₁]
        _ = (s₁ ≫ r₁) ≫ (s₁ ≫ r₁) ≫ (s₁ ≫ r₁) := by simp only [Category.assoc]
        _ = 𝟙 B₁ := by simp [hs₁]
    · calc (s₂ ≫ g ≫ r₁) ≫ (s₁ ≫ f ≫ r₂)
          = s₂ ≫ g ≫ (r₁ ≫ s₁) ≫ f ≫ r₂ := by simp only [Category.assoc]
        _ = s₂ ≫ g ≫ (e₁ ≫ f) ≫ r₂ := by rw [hr₁]; simp only [Category.assoc]
        _ = s₂ ≫ (g ≫ f) ≫ e₂ ≫ r₂ := by rw [hf]; simp only [Category.assoc]
        _ = s₂ ≫ (r₂ ≫ s₂) ≫ (r₂ ≫ s₂) ≫ r₂ := by rw [hgf, ← hr₂]
        _ = (s₂ ≫ r₂) ≫ (s₂ ≫ r₂) ≫ (s₂ ≫ r₂) := by simp only [Category.assoc]
        _ = 𝟙 B₂ := by simp [hs₂]
