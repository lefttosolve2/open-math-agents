import OMAStatements.S_mo_135135
import Mathlib

/-!
# Proof of mo-135135: Symmetrization unit is an isomorphism on discrete simplicial sets

Exhibits an explicit inverse `ψ : const Shapeᵒᵖ A ⟶ H.obj (const SimplexCategoryᵒᵖ A)` to
`φ := H.map e.hom ≫ adj.counit.app (const Shapeᵒᵖ A)`, using naturality of `adj.unit` along the
unique maps to the terminal object `[0]` (`⟨0⟩`), the right triangle identity for `adj`, and
injectivity of `(adj.homEquiv _ _).symm`. Thus `L.map φ` and hence `adj.unit.app _` are
isomorphisms.
-/

namespace OMA.P_mo_135135

open OMA.S_mo_135135 CategoryTheory

private def toZero (n : ℕ) : SimplexCategory.mk n ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

private lemma toZero_eq {a b : Shape} (f : a ⟶ b) :
    f ≫ inclusion.map (toZero b.dim) = inclusion.map (toZero a.dim) := by
  funext x
  exact Fin.ext (by
    have h1 := ((f ≫ inclusion.map (toZero b.dim)) x).isLt
    have h2 := (inclusion.map (toZero a.dim) x).isLt
    change _ < 1 at h1 h2
    omega)

theorem main_proof : ∀ A : Type, IsIso (adj.unit.app ((Functor.const _).obj A)) := by
  intro A
  let K : SimplexCategoryᵒᵖ ⥤ Type 0 := (Functor.const SimplexCategoryᵒᵖ).obj A
  let K' : Shapeᵒᵖ ⥤ Type 0 := (Functor.const Shapeᵒᵖ).obj A
  let e : K ≅ L.obj K' := NatIso.ofComponents (fun _ => Iso.refl A)
  let φ : H.obj K ⟶ K' := H.map e.hom ≫ adj.counit.app K'
  have htri : adj.unit.app K ≫ L.map φ = e.hom := by
    have hnat : adj.unit.app K ≫ L.map (H.map e.hom) = e.hom ≫ adj.unit.app (L.obj K') :=
      (adj.unit.naturality e.hom).symm
    dsimp only [φ]
    rw [Functor.map_comp, ← Category.assoc, hnat, Category.assoc,
      adj.right_triangle_components, Category.comp_id]
  let ψ : K' ⟶ H.obj K :=
    { app := fun s => (adj.unit.app K).app (Opposite.op (SimplexCategory.mk s.unop.dim))
      naturality := by
        rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ f
        have hs : (adj.unit.app K).app (Opposite.op (SimplexCategory.mk m)) =
            (adj.unit.app K).app (Opposite.op (SimplexCategory.mk 0)) ≫
              (H.obj K).map (inclusion.op.map (toZero m).op) := by
          have hn := (adj.unit.app K).naturality (toZero m).op
          dsimp only [K, Functor.const_obj_map] at hn
          simpa using hn
        have ht : (adj.unit.app K).app (Opposite.op (SimplexCategory.mk n)) =
            (adj.unit.app K).app (Opposite.op (SimplexCategory.mk 0)) ≫
              (H.obj K).map (inclusion.op.map (toZero n).op) := by
          have hn := (adj.unit.app K).naturality (toZero n).op
          dsimp only [K, Functor.const_obj_map] at hn
          simpa using hn
        let f' : inclusion.op.obj (Opposite.op (SimplexCategory.mk m)) ⟶ Opposite.op ⟨n⟩ := f
        have hcomp : inclusion.op.map (toZero m).op ≫ f' =
            inclusion.op.map (toZero n).op := by
          apply Quiver.Hom.unop_inj
          change f.unop ≫ inclusion.map (toZero m) = inclusion.map (toZero n)
          exact toZero_eq f.unop
        have hmap : (H.obj K).map (inclusion.op.map (toZero m).op) ≫ (H.obj K).map f' =
            (H.obj K).map (inclusion.op.map (toZero n).op) := by
          rw [← Functor.map_comp, hcomp]
          rfl
        change (adj.unit.app K).app (Opposite.op (SimplexCategory.mk n)) =
            (adj.unit.app K).app (Opposite.op (SimplexCategory.mk m)) ≫ (H.obj K).map f'
        rw [hs, ht, Category.assoc, hmap]
        rfl }
  have hψφ : ψ ≫ φ = 𝟙 K' := by
    ext ⟨⟨m⟩⟩ x
    exact congrArg (fun η : K ⟶ L.obj K' =>
      ConcreteCategory.hom (η.app (Opposite.op (SimplexCategory.mk m))) x) htri
  have hφψ : φ ≫ ψ = 𝟙 (H.obj K) := by
    refine (adj.homEquiv K (H.obj K)).injective ?_
    have hid : L.map (𝟙 (H.obj K)) = 𝟙 (L.obj (H.obj K)) := L.map_id _
    rw [adj.homEquiv_unit, adj.homEquiv_unit, Functor.map_comp, ← Category.assoc, htri, hid]
    erw [Category.comp_id]
    ext ⟨⟨m⟩⟩ a
    rfl
  have : IsIso φ := ⟨⟨ψ, hφψ, hψφ⟩⟩
  have : IsIso (L.map φ) := Functor.map_isIso L φ
  have hunit : adj.unit.app K = e.hom ≫ inv (L.map φ) := by
    rw [← htri, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hunit]
  infer_instance

end OMA.P_mo_135135

theorem OMA.solution : type_of% @OMA.S_mo_135135.main := OMA.P_mo_135135.main_proof
