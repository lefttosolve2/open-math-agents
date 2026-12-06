import OMAStatements.S_mo_333463

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.X_mo_333463

lemma unit_comm {C : Type*} [Category C] [MonoidalCategory C] (f g : 𝟙_ C ⟶ 𝟙_ C) :
    f ≫ g = g ≫ f := by
  have hg : (𝟙_ C ◁ g) = (ρ_ _).hom ≫ g ≫ (ρ_ _).inv := by
    rw [← unitors_equal, ← unitors_inv_equal]; simp
  have hf : (f ▷ 𝟙_ C) = (ρ_ _).hom ≫ f ≫ (ρ_ _).inv := by simp
  have := whisker_exchange f g
  rw [hg, hf] at this
  simpa using this.symm

theorem X1 (K : Type*) [Field K] (C : Type*) [Category C] [Abelian C]
    [Linear K C] [MonoidalCategory C] [Module.Finite K (End (𝟙_ C))]
    (n : ℕ) (S : Fin n → C) [HasBiproduct S] [∀ i, Simple (S i)] (φ : 𝟙_ C ≅ ⨁ S) :
    (∀ f g : End (𝟙_ C), f * g = g * f) ∧ IsSemisimpleRing (End (𝟙_ C)) := by
  have hcomm : ∀ f g : End (𝟙_ C), f * g = g * f := fun f g => unit_comm g f
  refine ⟨hcomm, ?_⟩
  let _ : CommRing (End (𝟙_ C)) := { (inferInstance : Ring (End (𝟙_ C))) with mul_comm := hcomm }
  have : IsArtinianRing (End (𝟙_ C)) := IsArtinianRing.of_finite K (End (𝟙_ C))
  have : IsReduced (End (𝟙_ C)) := by
    refine ⟨fun f ⟨k, hk⟩ => ?_⟩
    let ι' : ∀ i, S i ⟶ 𝟙_ C := fun i => biproduct.ι S i ≫ φ.inv
    let π' : ∀ i, 𝟙_ C ⟶ S i := fun i => φ.hom ≫ biproduct.π S i
    have hιπ : ∀ i, ι' i ≫ π' i = 𝟙 _ := by intro i; simp [ι', π']
    have htot : 𝟙 (𝟙_ C) = ∑ i, π' i ≫ ι' i := by
      have : ∑ i, π' i ≫ ι' i = φ.hom ≫ (∑ i, biproduct.π S i ≫ biproduct.ι S i) ≫ φ.inv := by
        simp only [π', ι', Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      rw [this, biproduct.total]; simp
    clear_value ι' π'
    let d : ∀ i, End (S i) := fun i => ι' i ≫ f ≫ π' i
    have hd : ∀ i, ι' i ≫ f = d i ≫ ι' i := by
      intro i
      calc ι' i ≫ f = ι' i ≫ ((π' i ≫ ι' i) ≫ f) := by simp only [← Category.assoc, hιπ, Category.id_comp]
        _ = ι' i ≫ (f ≫ (π' i ≫ ι' i)) := by rw [unit_comm (π' i ≫ ι' i) f]
        _ = d i ≫ ι' i := by simp [d]
    have hpow : ∀ i (m : ℕ), ι' i ≫ (f ^ m) = (d i ^ m) ≫ ι' i := by
      intro i m
      induction m with
      | zero => simp [End.one_def]
      | succ m ih =>
        rw [pow_succ', pow_succ', End.mul_def, End.mul_def, ← Category.assoc, ih, Category.assoc,
          hd]
        simp only [d, Category.assoc]
    have hd0 : ∀ i, d i = 0 := by
      intro i
      have h1 : d i ^ k = 0 := by
        have := hpow i k
        rw [hk, Limits.comp_zero] at this
        have h2 := congrArg (· ≫ π' i) this
        simp only [Limits.zero_comp, Category.assoc, hιπ, Category.comp_id] at h2
        exact h2.symm
      exact IsNilpotent.eq_zero ⟨k, h1⟩
    have hz : ∀ i, ι' i ≫ f = 0 := fun i => by rw [hd, hd0, Limits.zero_comp]
    change (f : 𝟙_ C ⟶ 𝟙_ C) = 0
    rw [← Category.id_comp f, htot, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hz, Limits.comp_zero]
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

end OMA.X_mo_333463

theorem OMA.solution : type_of% @OMA.S_mo_333463.main := by
  intro K _ C _ _ _ _ _ n S _ _ φ
  exact OMA.X_mo_333463.X1 K C n S φ
