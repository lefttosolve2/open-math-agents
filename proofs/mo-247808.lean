import OMAStatements.S_mo_247808
import Mathlib

/-!
# Proof of mo-247808: Conjugacy invariance of sections in the étale homotopy exact sequence

Transports the section `s` along `γ : Fₐ ≅ Fₓ` and identifies the `δ`-conjugates with
`k`-conjugates via `k := γ.symm ≪≫ δ` in the forward direction and `δ := γ ≪≫ k` in the
reverse direction, cancelling base-projection isomorphisms via `Iso.ext`.
-/

namespace OMA.P_mo_247808

open OMA.S_mo_247808 CategoryTheory

theorem main_proof : ∀ {C D : Type*} [Category C] [Category D]
    {Fₐ Fₓ : C} (R : C ⥤ D) {B : D} (iₐ : R.obj Fₐ ≅ B) (iₓ : R.obj Fₓ ≅ B)
    (s : Aut B →* Aut Fₐ),
    (∀ g, iₐ.symm ≪≫ R.mapIso (s g) ≪≫ iₐ = g) →
    (γ : Fₐ ≅ Fₓ) → (R.mapIso γ = iₐ ≪≫ iₓ.symm) →
    ((∀ g, iₓ.symm ≪≫ R.mapIso (γ.symm ≪≫ s g ≪≫ γ) ≪≫ iₓ = g) ∧
    ∀ t : Aut B → Aut Fₓ,
      (∃ δ : Fₐ ≅ Fₓ, R.mapIso δ = iₐ ≪≫ iₓ.symm ∧
        ∀ g, t g = δ.symm ≪≫ s g ≪≫ δ) ↔
      (∃ k : Aut Fₓ, R.mapIso k = Iso.refl (R.obj Fₓ) ∧
        ∀ g, t g = k.symm ≪≫ (γ.symm ≪≫ s g ≪≫ γ) ≪≫ k)) := by
  intro C D _ _ Fₐ Fₓ R B iₐ iₓ s hs γ hγ
  have hγ1 : R.map γ.hom = iₐ.hom ≫ iₓ.inv := congrArg Iso.hom hγ
  have hγ2 : R.map γ.inv = iₓ.hom ≫ iₐ.inv := congrArg Iso.inv hγ
  constructor
  · intro g
    have hsg : iₐ.inv ≫ R.map (s g).hom ≫ iₐ.hom = g.hom := congrArg Iso.hom (hs g)
    ext
    change iₓ.inv ≫ R.map (γ.inv ≫ (s g).hom ≫ γ.hom) ≫ iₓ.hom = g.hom
    rw [Functor.map_comp, Functor.map_comp, hγ2, hγ1]
    calc iₓ.inv ≫ ((iₓ.hom ≫ iₐ.inv) ≫ R.map (s g).hom ≫ (iₐ.hom ≫ iₓ.inv)) ≫ iₓ.hom
        = (iₓ.inv ≫ iₓ.hom) ≫ (iₐ.inv ≫ R.map (s g).hom ≫ iₐ.hom) ≫ (iₓ.inv ≫ iₓ.hom) := by
            simp only [Category.assoc]
      _ = 𝟙 B ≫ g.hom ≫ 𝟙 B := by rw [Iso.inv_hom_id, hsg]
      _ = g.hom := by simp
  · intro t
    constructor
    · rintro ⟨δ, hδ, ht⟩
      refine ⟨γ.symm ≪≫ δ, ?_, fun g => ?_⟩
      · have hδ1 : R.map δ.hom = iₐ.hom ≫ iₓ.inv := congrArg Iso.hom hδ
        ext
        change R.map (γ.inv ≫ δ.hom) = 𝟙 (R.obj Fₓ)
        rw [Functor.map_comp, hγ2, hδ1]
        calc (iₓ.hom ≫ iₐ.inv) ≫ (iₐ.hom ≫ iₓ.inv)
            = iₓ.hom ≫ (iₐ.inv ≫ iₐ.hom) ≫ iₓ.inv := by simp only [Category.assoc]
          _ = 𝟙 (R.obj Fₓ) := by simp
      · ext
        rw [ht g]
        change δ.inv ≫ (s g).hom ≫ δ.hom =
          (δ.inv ≫ γ.hom) ≫ (γ.inv ≫ (s g).hom ≫ γ.hom) ≫ (γ.inv ≫ δ.hom)
        calc δ.inv ≫ (s g).hom ≫ δ.hom
            = δ.inv ≫ (𝟙 Fₐ ≫ (s g).hom ≫ 𝟙 Fₐ) ≫ δ.hom := by simp
          _ = δ.inv ≫ ((γ.hom ≫ γ.inv) ≫ (s g).hom ≫ (γ.hom ≫ γ.inv)) ≫ δ.hom := by
              rw [Iso.hom_inv_id]
          _ = (δ.inv ≫ γ.hom) ≫ (γ.inv ≫ (s g).hom ≫ γ.hom) ≫ (γ.inv ≫ δ.hom) := by
              simp only [Category.assoc]
    · rintro ⟨k, hk, ht⟩
      refine ⟨γ ≪≫ k, ?_, fun g => ?_⟩
      · have hk1 : R.map k.hom = 𝟙 (R.obj Fₓ) := congrArg Iso.hom hk
        ext
        change R.map (γ.hom ≫ k.hom) = iₐ.hom ≫ iₓ.inv
        rw [Functor.map_comp, hγ1, hk1, Category.comp_id]
      · ext
        rw [ht g]
        change k.inv ≫ (γ.inv ≫ (s g).hom ≫ γ.hom) ≫ k.hom =
          (k.inv ≫ γ.inv) ≫ (s g).hom ≫ (γ.hom ≫ k.hom)
        simp only [Category.assoc]

end OMA.P_mo_247808

theorem OMA.solution : type_of% @OMA.S_mo_247808.main := OMA.P_mo_247808.main_proof
