import OMAStatements.S_arxiv_1911_04281
import Mathlib
open CategoryTheory CategoryTheory.Limits

private def pc {C : Type*} [Category C] [Abelian C] [Linear ℂ C] (T : C) {X Y : C} (f : X ⟶ Y) : (T ⟶ X) →ₗ[ℂ] (T ⟶ Y) where
  toFun u := u ≫ f
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_04281.main := by
  intro C _ _ _ hfd S hS hI
  obtain ⟨e⟩ := hI
  let T := S.X₃
  let a := pc T S.f
  let b := pc T S.g
  letI := hS.mono_f
  letI := hS.epi_g
  have ha : Function.Injective a := fun x y h => (cancel_mono S.f).1 h
  have hk : b.ker = a.range := by
    ext x
    constructor
    · intro hx
      change x ≫ S.g = 0 at hx
      exact ⟨hS.exact.lift x hx, hS.exact.lift_f x hx⟩
    · rintro ⟨u,rfl⟩
      change (u ≫ S.f) ≫ S.g = 0
      simp
  let E : (T ⟶ S.X₂) ≃ₗ[ℂ] ((T ⟶ S.X₁) × (T ⟶ S.X₃)) :=
    { toFun := fun x => (x ≫ e.hom ≫ biprod.fst, x ≫ e.hom ≫ biprod.snd)
      invFun := fun p => biprod.lift p.1 p.2 ≫ e.inv
      left_inv := by intro x; apply (cancel_mono e.hom).1; simp only [Category.assoc, e.inv_hom_id, Category.comp_id]; ext <;> simp
      right_inv := by intro p; simp
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hd := E.finrank_eq
  rw [Module.finrank_prod] at hd
  have hb := b.finrank_range_add_finrank_ker
  rw [hk, LinearMap.finrank_range_of_inj ha] at hb
  have ht : b.range = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨s,hs⟩ := LinearMap.range_eq_top.mp ht (𝟙 T)
  change s ≫ S.g = 𝟙 _ at hs
  let p := 𝟙 S.X₂ - S.g ≫ s
  have hp : p ≫ S.g = 0 := by simp [p, Preadditive.sub_comp, hs, T]
  let r := hS.exact.lift p hp
  have hr : r ≫ S.f = p := hS.exact.lift_f p hp
  refine ⟨⟨r, s, ?_, hs, ?_⟩⟩
  · apply (cancel_mono S.f).1
    simp [Category.assoc, hr, p, Preadditive.comp_sub, ← Category.assoc S.f S.g]
  · rw [hr]; exact sub_add_cancel _ _
