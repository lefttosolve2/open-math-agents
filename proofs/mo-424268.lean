import OMAStatements.S_mo_424268

open CategoryTheory

namespace OMA.X424268

abbrev M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

noncomputable def dd (n : ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  if n = -2 then 𝟙 _ else 0

noncomputable def K : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of ℤ ℤ) dd (by
    intro n
    unfold dd
    by_cases h : n = -2
    · subst h; simp
    · simp [h])

noncomputable def hh : ∀ i j, (ComplexShape.up ℤ).Rel j i → (K.X i ⟶ K.X j) :=
  fun i _ _ => if i = 0 ∨ i = -1 then 𝟙 (ModuleCat.of ℤ ℤ) else 0

lemma Kd (i j : ℤ) : K.d i j = if i = -2 ∧ j = -1 then 𝟙 (ModuleCat.of ℤ ℤ) else 0 := by
  by_cases hij : i + 1 = j
  · subst hij
    rw [show K.d i (i+1) = dd i by unfold K; exact CochainComplex.of_d (fun _ => ModuleCat.of ℤ ℤ) dd _]
    unfold dd
    by_cases h : i = -2
    · subst h; simp; rfl
    · simp [h]; rfl
  · rw [K.shape i j (by simpa using hij)]
    have : ¬ (i = -2 ∧ j = -1) := by omega
    simp only [this, if_false]; rfl

end OMA.X424268

open OMA.X424268 in
theorem OMA.solution : type_of% @OMA.S_mo_424268.main := by
  intro H
  have := H K K K _ 0 _ 0 (Homotopy.nullHomotopy' hh) (Homotopy.nullHomotopy' hh)
  have h2 := congrArg (fun X => X.hom 0 (-1)) this
  dsimp [Homotopy.trans, Homotopy.compRight, Homotopy.compLeft, Homotopy.nullHomotopy', Homotopy.nullHomotopy] at h2
  rw [Homotopy.nullHomotopicMap'_f (c := ComplexShape.up ℤ) (k₂ := -2) (k₁ := -1) (k₀ := 0) (by simp) (by simp)] at h2
  rw [Homotopy.nullHomotopicMap'_f (c := ComplexShape.up ℤ) (k₂ := -1) (k₁ := 0) (k₀ := 1) (by simp) (by simp)] at h2
  simp [Kd, hh] at h2
  change (𝟙 M ≫ ((0 : M ⟶ M) ≫ 𝟙 M + 𝟙 M ≫ 𝟙 M) + (0 : M ⟶ M) ≫ 𝟙 M) =
    ((0 : M ⟶ M) ≫ (0 : M ⟶ M) + 𝟙 M ≫ (0 : M ⟶ M)) ≫ 𝟙 M + 𝟙 M ≫ (0 : M ⟶ M) at h2
  simp only [Category.id_comp, Category.comp_id, Limits.zero_comp, Limits.comp_zero, zero_add, add_zero] at h2
  have h4 := congrArg (fun φ => ModuleCat.Hom.hom φ (1:ℤ)) h2
  simp at h4
