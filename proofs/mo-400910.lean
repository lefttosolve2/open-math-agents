import OMAStatements.S_mo_400910
import Mathlib

open OMA.S_mo_400910
open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace OMA.P_mo_400910

/-! The constant simplicial object at the abelian group `ℤ` is projective (maps out of it are
determined in degree `0`, since `⦋0⦌` is terminal in the simplex category), each of its levels
is `ℤ`, which is projective, but the identity is not simplicially homotopic to `0`: in degree `0`
both face maps are identities, so `h_0 = 𝟙` and `h_0 = 0`. -/

noncomputable abbrev ZInt : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

noncomputable abbrev KZ : SimplicialObject (ModuleCat.{0} ℤ) :=
  (Functor.const SimplexCategoryᵒᵖ).obj ZInt

lemma tmap_comp {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (SimplexCategory.isTerminalZero.from (unop n)).op ≫ f =
      (SimplexCategory.isTerminalZero.from (unop m)).op := by
  apply Quiver.Hom.unop_inj
  exact SimplexCategory.isTerminalZero.hom_ext _ _

lemma KZ_projective : Projective KZ where
  factors {E X} φ e he := by
    have : Epi (e.app (op ⦋0⦌)) := (NatTrans.epi_iff_epi_app e).1 he _
    have hZ : Projective ZInt := ModuleCat.projective_of_categoryTheory_projective ZInt
    obtain ⟨q, hq⟩ := hZ.factors (φ.app (op ⦋0⦌)) (e.app (op ⦋0⦌))
    refine ⟨{ app := fun n => q ≫ E.map (SimplexCategory.isTerminalZero.from (unop n)).op,
              naturality := ?_ }, ?_⟩
    · intro n m f
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
        ← Functor.map_comp, tmap_comp]
    · apply NatTrans.ext
      funext n
      simp only [NatTrans.comp_app, Category.assoc]
      rw [e.naturality, reassoc_of% hq]
      have := φ.naturality (SimplexCategory.isTerminalZero.from (unop n)).op
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at this
      exact this.symm

lemma KZ_one_ne_zero : (𝟙 ZInt : ZInt ⟶ ZInt) ≠ 0 := by
  intro h
  have := congrArg (fun f : ZInt ⟶ ZInt => f.hom (1 : ℤ)) h
  simp at this

lemma KZ_not_null : ¬ IsNullHomotopic KZ := by
  unfold IsNullHomotopic
  rintro (h | h)
  · obtain ⟨H⟩ := h
    have h1 := H.h_zero_comp_δ_zero 0
    have h2 := H.h_last_comp_δ_last 0
    simp only [SimplicialObject.δ, Functor.const_obj_map] at h1 h2
    simp only [Fin.last_zero, Category.comp_id, NatTrans.app_zero, NatTrans.id_app] at h1 h2
    exact KZ_one_ne_zero (h2.symm.trans h1)
  · obtain ⟨H⟩ := h
    have h1 := H.h_zero_comp_δ_zero 0
    have h2 := H.h_last_comp_δ_last 0
    simp only [SimplicialObject.δ, Functor.const_obj_map] at h1 h2
    simp only [Fin.last_zero, Category.comp_id, NatTrans.app_zero, NatTrans.id_app] at h1 h2
    exact KZ_one_ne_zero (h1.symm.trans h2)

end OMA.P_mo_400910

open OMA.P_mo_400910
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400910.main) := by
  intro h
  exact KZ_not_null ((h _ KZ).1 KZ_projective).2
