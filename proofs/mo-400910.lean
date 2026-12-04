import OMAStatements.S_mo_400910
import Mathlib

-- Credit: @Oceanswave

open CategoryTheory Simplicial OMA.S_mo_400910

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400910.main) := by
  intro h
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let P : SimplicialObject (ModuleCat.{0} ℚ) := (Functor.const SimplexCategoryᵒᵖ).obj Q
  have hproj : Projective P := by
    refine ⟨fun {E X} f e _ => ?_⟩
    have hepi : Function.Surjective (e.app (Opposite.op ⦋0⦌)) :=
      (ModuleCat.epi_iff_surjective (e.app (Opposite.op ⦋0⦌))).mp inferInstance
    obtain ⟨v, hv⟩ := hepi ((f.app (Opposite.op ⦋0⦌)) (1 : ℚ))
    change (e.app (Opposite.op ⦋0⦌)).hom v = (f.app (Opposite.op ⦋0⦌)).hom (1 : ℚ) at hv
    let u0 : Q ⟶ E.obj (Opposite.op ⦋0⦌) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (E.obj (Opposite.op ⦋0⦌)) v)
    have hu0 : u0 ≫ e.app (Opposite.op ⦋0⦌) = f.app (Opposite.op ⦋0⦌) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      change (e.app (Opposite.op ⦋0⦌)).hom (q • v) = (f.app (Opposite.op ⦋0⦌)).hom q
      rw [map_smul, hv, ← map_smul, smul_eq_mul, mul_one]
    refine ⟨{ app := fun n => u0 ≫ E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
              naturality := fun n m g => ?_ }, ?_⟩
    · change 𝟙 Q ≫ u0 ≫ E.map (SimplexCategory.const m.unop ⦋0⦌ 0).op =
        (u0 ≫ E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op) ≫ E.map g
      rw [Category.id_comp, Category.assoc, ← Functor.map_comp]
      have hconst : (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ g =
          (SimplexCategory.const m.unop ⦋0⦌ 0).op :=
        Quiver.Hom.unop_inj (SimplexCategory.eq_const_to_zero _)
      rw [hconst]
    · apply NatTrans.ext
      funext n
      change (u0 ≫ E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op) ≫ e.app n = f.app n
      rw [Category.assoc, e.naturality, ← Category.assoc, hu0, ← f.naturality]
      exact Category.id_comp _
  have hnh : IsNullHomotopic P := ((h (ModuleCat.{0} ℚ) P).mp hproj).2
  have hid0 : (𝟙 Q : Q ⟶ Q) = 0 := by
    rcases hnh with h1 | h2
    · obtain ⟨H⟩ := h1
      have h0 : H.h (0 : Fin 1) ≫ 𝟙 Q = (0 : Q ⟶ Q) := H.h_zero_comp_δ_zero 0
      have h1' : H.h (0 : Fin 1) ≫ 𝟙 Q = 𝟙 Q := H.h_last_comp_δ_last 0
      rw [← h1', h0]
    · obtain ⟨H⟩ := h2
      have h0 : H.h (0 : Fin 1) ≫ 𝟙 Q = 𝟙 Q := H.h_zero_comp_δ_zero 0
      have h1' : H.h (0 : Fin 1) ≫ 𝟙 Q = (0 : Q ⟶ Q) := H.h_last_comp_δ_last 0
      rw [← h0, h1']
  have h10 : (1 : ℚ) = 0 := congrArg (fun φ : Q ⟶ Q => φ.hom (1 : ℚ)) hid0
  norm_num at h10
