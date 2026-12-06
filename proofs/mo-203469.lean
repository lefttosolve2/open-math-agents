import OMAStatements.S_mo_203469

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_203469.main := by
  intro C _ A B D f g _ _ _ hnotMono _ hMonoFG
  have hnot : ¬ ∀ (T : C) (k₁ k₂ : T ⟶ B), k₁ ≫ g = k₂ ≫ g → k₁ = k₂ := by
    intro hall
    exact hnotMono ⟨fun {T} k₁ k₂ h => hall T k₁ k₂ h⟩
  push Not at hnot
  obtain ⟨T, k₁, k₂, hkg, hne⟩ := hnot
  by_cases h1 : ∃ (P : C) (e : P ⟶ T) (a : P ⟶ A), Epi e ∧ e ≫ k₁ = a ≫ f
  · obtain ⟨P, e, a, hEpiE, hek1⟩ := h1
    refine ⟨P, e ≫ k₂, ?_⟩
    rintro ⟨Q, e', a', hEpiE', he'k⟩
    have hfg : a' ≫ (f ≫ g) = (e' ≫ a) ≫ (f ≫ g) := by
      calc a' ≫ (f ≫ g)
          = (a' ≫ f) ≫ g := (Category.assoc a' f g).symm
        _ = (e' ≫ (e ≫ k₂)) ≫ g := by rw [← he'k]
        _ = e' ≫ e ≫ (k₂ ≫ g) := by simp [Category.assoc]
        _ = e' ≫ e ≫ (k₁ ≫ g) := by rw [← hkg]
        _ = e' ≫ (e ≫ k₁) ≫ g := by simp [Category.assoc]
        _ = e' ≫ (a ≫ f) ≫ g := by rw [hek1]
        _ = (e' ≫ a) ≫ (f ≫ g) := by simp [Category.assoc]
    have ha' : a' = e' ≫ a := (@Mono.right_cancellation _ _ _ _ (f ≫ g) hMonoFG Q a' (e' ≫ a) hfg)
    have he'eq : e' ≫ (e ≫ k₂) = e' ≫ (e ≫ k₁) := by
      calc e' ≫ (e ≫ k₂)
          = a' ≫ f := he'k
        _ = (e' ≫ a) ≫ f := by rw [ha']
        _ = e' ≫ (a ≫ f) := Category.assoc e' a f
        _ = e' ≫ (e ≫ k₁) := by rw [← hek1]
    have heeq : e ≫ k₂ = e ≫ k₁ := @Epi.left_cancellation _ _ _ _ e' hEpiE' B (e ≫ k₂) (e ≫ k₁) he'eq
    have hkeq : k₂ = k₁ := @Epi.left_cancellation _ _ _ _ e hEpiE B k₂ k₁ heeq
    exact hne hkeq.symm
  · exact ⟨T, k₁, h1⟩
