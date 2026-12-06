import OMAStatements.S_mo_203469

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_203469.main := by
  intro C _ A B D f g _ _ _ hnot _ _
  by_contra h
  push Not at h
  apply hnot
  refine ⟨fun {Z} k₁ k₂ hk => ?_⟩
  obtain ⟨P₁, e₁, a₁, he₁, hsq₁⟩ := h Z k₁
  obtain ⟨P₂, e₂, a₂, he₂, hsq₂⟩ := h P₁ (e₁ ≫ k₂)
  have hcomp : (e₂ ≫ a₁) ≫ (f ≫ g) = a₂ ≫ (f ≫ g) := by
    calc (e₂ ≫ a₁) ≫ (f ≫ g)
        = e₂ ≫ (a₁ ≫ f) ≫ g := by simp only [Category.assoc]
      _ = e₂ ≫ (e₁ ≫ k₁) ≫ g := by rw [hsq₁]
      _ = e₂ ≫ e₁ ≫ (k₁ ≫ g) := by simp only [Category.assoc]
      _ = e₂ ≫ e₁ ≫ (k₂ ≫ g) := by rw [hk]
      _ = (e₂ ≫ (e₁ ≫ k₂)) ≫ g := by simp only [Category.assoc]
      _ = (a₂ ≫ f) ≫ g := by rw [hsq₂]
      _ = a₂ ≫ (f ≫ g) := by simp only [Category.assoc]
  have ha : e₂ ≫ a₁ = a₂ := (cancel_mono (f ≫ g)).mp hcomp
  have hk' : e₂ ≫ (e₁ ≫ k₁) = e₂ ≫ (e₁ ≫ k₂) := by
    calc e₂ ≫ (e₁ ≫ k₁)
        = e₂ ≫ (a₁ ≫ f) := by rw [hsq₁]
      _ = (e₂ ≫ a₁) ≫ f := by simp only [Category.assoc]
      _ = a₂ ≫ f := by rw [ha]
      _ = e₂ ≫ (e₁ ≫ k₂) := hsq₂.symm
  have : Epi e₂ := he₂
  have : Epi e₁ := he₁
  exact (cancel_epi e₁).mp ((cancel_epi e₂).mp hk')
