import OMAStatements.S_mo_333463

namespace Sol333463
open CategoryTheory CategoryTheory.Limits MonoidalCategory

theorem unitComm {C : Type*} [Category C] [MonoidalCategory C] (f g : 𝟙_ C ⟶ 𝟙_ C) :
    f ≫ g = g ≫ f := by
  have hf : f = (ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
    rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have hg : g = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g) ≫ (λ_ (𝟙_ C)).hom := by
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have hf' : f = (λ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
    rw [unitors_equal, unitors_inv_equal]; exact hf
  have hg' : g = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom := by
    rw [← unitors_equal, ← unitors_inv_equal]; exact hg
  calc f ≫ g = ((ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) ≫
        ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom) := by rw [← hf, ← hg']
    _ = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g) ≫ (f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc]
    _ = ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom) ≫
        ((ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = g ≫ f := by rw [← hf, ← hg']


variable {C : Type*} [Category C] [Abelian C] [MonoidalCategory C]
  {n : ℕ} {S : Fin n → C} [HasBiproduct S]

/-- The diagonal component of an endomorphism of the unit. -/
noncomputable def comp (e : 𝟙_ C ≅ ⨁ S) (i : Fin n) (z : 𝟙_ C ⟶ 𝟙_ C) : S i ⟶ S i :=
  biproduct.ι S i ≫ e.inv ≫ z ≫ e.hom ≫ biproduct.π S i

theorem idem (e : 𝟙_ C ≅ ⨁ S) (i : Fin n) :
    e.hom ≫ biproduct.π S i =
      (e.hom ≫ biproduct.π S i ≫ biproduct.ι S i ≫ e.inv) ≫ e.hom ≫ biproduct.π S i := by
  simp

theorem idem' (e : 𝟙_ C ≅ ⨁ S) (i : Fin n) :
    biproduct.ι S i ≫ e.inv =
      biproduct.ι S i ≫ e.inv ≫ (e.hom ≫ biproduct.π S i ≫ biproduct.ι S i ≫ e.inv) := by
  simp

theorem comp_mul (e : 𝟙_ C ≅ ⨁ S) (i : Fin n) (z w : 𝟙_ C ⟶ 𝟙_ C) :
    comp e i (z ≫ w) = comp e i z ≫ comp e i w := by
  unfold comp
  have h := unitComm z (e.hom ≫ biproduct.π S i ≫ biproduct.ι S i ≫ e.inv)
  calc biproduct.ι S i ≫ e.inv ≫ (z ≫ w) ≫ e.hom ≫ biproduct.π S i
      = (biproduct.ι S i ≫ e.inv ≫ (e.hom ≫ biproduct.π S i ≫ biproduct.ι S i ≫ e.inv)) ≫ z ≫ w ≫
          e.hom ≫ biproduct.π S i := by rw [← idem']; simp
    _ = biproduct.ι S i ≫ e.inv ≫ (z ≫ (e.hom ≫ biproduct.π S i ≫ biproduct.ι S i ≫ e.inv)) ≫ w ≫
          e.hom ≫ biproduct.π S i := by rw [h]; simp
    _ = _ := by simp

/-- `comp e i` as a monoid hom. -/
noncomputable def compHom (e : 𝟙_ C ≅ ⨁ S) (i : Fin n) : End (𝟙_ C) →* End (S i) where
  toFun z := comp e i z
  map_one' := by simp [comp, End.one_def]
  map_mul' z w := by
    simp only [End.mul_def]
    rw [comp_mul]

theorem offdiag (e : 𝟙_ C ≅ ⨁ S) (i j : Fin n) (hij : j ≠ i) (z : 𝟙_ C ⟶ 𝟙_ C) :
    biproduct.ι S j ≫ e.inv ≫ z ≫ e.hom ≫ biproduct.π S i = 0 := by
  have h := unitComm z (e.hom ≫ biproduct.π S i ≫ biproduct.ι S i ≫ e.inv)
  calc biproduct.ι S j ≫ e.inv ≫ z ≫ e.hom ≫ biproduct.π S i
      = biproduct.ι S j ≫ e.inv ≫ (z ≫ (e.hom ≫ biproduct.π S i ≫ biproduct.ι S i ≫ e.inv)) ≫
          e.hom ≫ biproduct.π S i := by
        rw [Category.assoc z, ← idem]
    _ = 0 := by
        rw [h]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, biproduct.ι_π_ne S hij, zero_comp]

theorem reduced (e : 𝟙_ C ≅ ⨁ S) [∀ i, Simple (S i)] : IsReduced (End (𝟙_ C)) := by
  constructor
  rintro x ⟨m, hm⟩
  have hdiag : ∀ i, comp e i x = 0 := by
    intro i
    have h1 : (compHom e i x) ^ m = 0 := by
      rw [← map_pow, hm]; simp [compHom, comp]
    have hr : IsReduced (End (S i)) := inferInstance
    exact hr.eq_zero _ ⟨m, h1⟩
  have hmid : e.inv ≫ x ≫ e.hom = 0 := by
    refine biproduct.hom_ext' _ _ (fun j => biproduct.hom_ext _ _ (fun i => ?_))
    simp only [Category.assoc, comp_zero, zero_comp]
    by_cases hij : j = i
    · subst hij; exact hdiag j
    · exact offdiag e i j hij x
  calc x = e.hom ≫ (e.inv ≫ x ≫ e.hom) ≫ e.inv := by simp
    _ = 0 := by rw [hmid]; simp

end Sol333463

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_333463.main := by
  intro K _ C _ _ _ _ _ n S _ _ e
  have hmul : ∀ f g : End (𝟙_ C), f * g = g * f := fun f g => by
    simp only [End.mul_def]; exact Sol333463.unitComm g f
  refine ⟨hmul, ?_⟩
  let _ : CommRing (End (𝟙_ C)) := { (inferInstance : Ring (End (𝟙_ C))) with mul_comm := hmul }
  have : IsArtinianRing (End (𝟙_ C)) := IsArtinianRing.of_finite K (End (𝟙_ C))
  have : IsReduced (End (𝟙_ C)) := Sol333463.reduced e
  exact IsArtinianRing.isSemisimpleRing_of_isReduced (End (𝟙_ C))
