import OMAStatements.S_mo_333463
import Mathlib

namespace OMA.P333463

open CategoryTheory CategoryTheory.Limits MonoidalCategory

lemma end_unit_comm {C : Type*} [Category C] [MonoidalCategory C] (f g : 𝟙_ C ⟶ 𝟙_ C) :
    f ≫ g = g ≫ f := by
  have h := whisker_exchange f g
  rw [id_whiskerLeft, whiskerRight_id, unitors_equal, unitors_inv_equal] at h
  simpa using h.symm

lemma sq_zero_aux {C : Type*} [Category C] [Abelian C] (X : C)
    (hcomm : ∀ f g : X ⟶ X, f ≫ g = g ≫ f)
    (n : ℕ) (S : Fin n → C) [∀ i, Simple (S i)]
    (p : ∀ j, X ⟶ S j) (q : ∀ j, S j ⟶ X)
    (hqp : ∀ j, q j ≫ p j = 𝟙 (S j))
    (htot : ∑ j, p j ≫ q j = 𝟙 X)
    (f : X ⟶ X) (hf : f ≫ f = 0) : f = 0 := by
  have key : ∀ j, f ≫ p j = 0 := by
    intro j
    have hc : f ≫ p j ≫ q j = p j ≫ q j ≫ f := by
      have := hcomm f (p j ≫ q j)
      simpa using this
    have hg : (q j ≫ f ≫ p j) ≫ (q j ≫ f ≫ p j) = 0 := by
      calc (q j ≫ f ≫ p j) ≫ (q j ≫ f ≫ p j)
          = q j ≫ f ≫ (p j ≫ q j ≫ f) ≫ p j := by simp
        _ = q j ≫ f ≫ (f ≫ p j ≫ q j) ≫ p j := by rw [← hc]
        _ = q j ≫ (f ≫ f) ≫ p j ≫ q j ≫ p j := by simp
        _ = 0 := by rw [hf]; simp
    have hg0 : q j ≫ f ≫ p j = 0 := by
      by_contra hne
      have := isIso_of_hom_simple hne
      exact hne ((cancel_epi (q j ≫ f ≫ p j)).1 (by rw [hg, comp_zero]))
    calc f ≫ p j = f ≫ p j ≫ q j ≫ p j := by rw [hqp, Category.comp_id]
      _ = (f ≫ p j ≫ q j) ≫ p j := by simp
      _ = (p j ≫ q j ≫ f) ≫ p j := by rw [hc]
      _ = p j ≫ (q j ≫ f ≫ p j) := by simp
      _ = 0 := by rw [hg0, comp_zero]
  calc f = f ≫ ∑ j, p j ≫ q j := by rw [htot, Category.comp_id]
    _ = ∑ j, (f ≫ p j) ≫ q j := by rw [Preadditive.comp_sum]; simp
    _ = 0 := by simp [key]

lemma sq_zero {C : Type*} [Category C] [Abelian C] (X : C)
    (hcomm : ∀ f g : X ⟶ X, f ≫ g = g ≫ f)
    (n : ℕ) (S : Fin n → C) [HasBiproduct S] [∀ i, Simple (S i)] (φ : X ≅ ⨁ S)
    (f : X ⟶ X) (hf : f ≫ f = 0) : f = 0 := by
  refine sq_zero_aux X hcomm n S (fun j => φ.hom ≫ biproduct.π S j)
    (fun j => biproduct.ι S j ≫ φ.inv) ?_ ?_ f hf
  · intro j; simp
  · have h1 : ∑ j, (φ.hom ≫ biproduct.π S j) ≫ (biproduct.ι S j ≫ φ.inv)
        = φ.hom ≫ (∑ j, biproduct.π S j ≫ biproduct.ι S j) ≫ φ.inv := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    rw [h1, biproduct.total]; simp

end OMA.P333463

open CategoryTheory CategoryTheory.Limits MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_333463.main := by
  intro K _ C _ _ _ _ _ n S _ _ φ
  have hcomm : ∀ f g : End (𝟙_ C), f * g = g * f :=
    fun f g => OMA.P333463.end_unit_comm g f
  refine ⟨hcomm, ?_⟩
  let : CommRing (End (𝟙_ C)) :=
    { (inferInstance : Ring (End (𝟙_ C))) with mul_comm := hcomm }
  have : IsArtinianRing (End (𝟙_ C)) := IsArtinianRing.of_finite K _
  have : IsReduced (End (𝟙_ C)) := by
    rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
    intro x hx
    rw [pow_two] at hx
    exact OMA.P333463.sq_zero (𝟙_ C) (fun f g => OMA.P333463.end_unit_comm f g) n S φ x hx
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _
