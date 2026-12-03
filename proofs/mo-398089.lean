import OMAStatements.S_mo_398089
import Mathlib

namespace OMA.S_mo_398089.Proof

open CategoryTheory

private lemma eq_of_comp_dom_cod {C : Type 1} [Category.{0} C] [Limits.HasBinaryProducts C]
    [Limits.HasPullbacks C] {D : InternalGroupoidData C}
    (hmono : Mono (Limits.prod.lift D.d₀ D.d₁))
    {Z : C} {f g : Z ⟶ D.R}
    (h₀ : f ≫ D.d₀ = g ≫ D.d₀) (h₁ : f ≫ D.d₁ = g ≫ D.d₁) :
    f = g := by
  have : Mono (Limits.prod.lift D.d₀ D.d₁) := hmono
  rw [← cancel_mono (Limits.prod.lift D.d₀ D.d₁)]
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Limits.prod.lift_fst, Category.assoc, Limits.prod.lift_fst, h₀]
  · rw [Category.assoc, Limits.prod.lift_snd, Category.assoc, Limits.prod.lift_snd, h₁]

private lemma lift_comp_m_dom {C : Type 1} [Category.{0} C] [Limits.HasPullbacks C]
    {D : InternalGroupoidData C}
    (hdom : D.m ≫ D.d₀ = Limits.pullback.fst D.d₁ D.d₀ ≫ D.d₀)
    {Z : C} (f g : Z ⟶ D.R) (w : f ≫ D.d₁ = g ≫ D.d₀) :
    (Limits.pullback.lift f g w ≫ D.m) ≫ D.d₀ = f ≫ D.d₀ := by
  rw [Category.assoc, hdom, ← Category.assoc, Limits.pullback.lift_fst]

private lemma lift_comp_m_cod {C : Type 1} [Category.{0} C] [Limits.HasPullbacks C]
    {D : InternalGroupoidData C}
    (hcod : D.m ≫ D.d₁ = Limits.pullback.snd D.d₁ D.d₀ ≫ D.d₁)
    {Z : C} (f g : Z ⟶ D.R) (w : f ≫ D.d₁ = g ≫ D.d₀) :
    (Limits.pullback.lift f g w ≫ D.m) ≫ D.d₁ = g ≫ D.d₁ := by
  rw [Category.assoc, hcod, ← Category.assoc, Limits.pullback.lift_snd]

private lemma main_proof :
    ∀ (C : Type 1) [Category.{0} C] [Limits.HasBinaryProducts C] [Limits.HasPullbacks C]
      (D : InternalGroupoidData C),
      IsInternalEquivRel D → IsInternalGroupoid D := by
  intro C _ _ _ D hE
  refine
    { id_dom := hE.id_dom
      id_cod := hE.id_cod
      comp_dom := hE.comp_dom
      comp_cod := hE.comp_cod
      inv_dom := hE.inv_dom
      inv_cod := hE.inv_cod
      left_unit := ?_
      right_unit := ?_
      assoc := ?_
      left_inv := ?_
      right_inv := ?_ }
  · apply eq_of_comp_dom_cod hE.mono
    · rw [lift_comp_m_dom hE.comp_dom, Category.assoc, hE.id_dom, Category.comp_id,
        Category.id_comp]
    · rw [lift_comp_m_cod hE.comp_cod]
  · apply eq_of_comp_dom_cod hE.mono
    · rw [lift_comp_m_dom hE.comp_dom]
    · rw [lift_comp_m_cod hE.comp_cod, Category.assoc, hE.id_cod, Category.comp_id,
        Category.id_comp]
  · dsimp only
    apply eq_of_comp_dom_cod hE.mono
    · rw [lift_comp_m_dom hE.comp_dom, lift_comp_m_dom hE.comp_dom,
        Category.assoc, hE.comp_dom, Category.assoc]
    · rw [lift_comp_m_cod hE.comp_cod, lift_comp_m_cod hE.comp_cod,
        lift_comp_m_cod hE.comp_cod]
  · apply eq_of_comp_dom_cod hE.mono
    · rw [lift_comp_m_dom hE.comp_dom, hE.inv_dom, Category.assoc, hE.id_dom, Category.comp_id]
    · rw [lift_comp_m_cod hE.comp_cod, Category.id_comp, Category.assoc, hE.id_cod,
        Category.comp_id]
  · apply eq_of_comp_dom_cod hE.mono
    · rw [lift_comp_m_dom hE.comp_dom, Category.id_comp, Category.assoc, hE.id_dom,
        Category.comp_id]
    · rw [lift_comp_m_cod hE.comp_cod, hE.inv_cod, Category.assoc, hE.id_cod, Category.comp_id]

end OMA.S_mo_398089.Proof

theorem OMA.solution : type_of% @OMA.S_mo_398089.main :=
  OMA.S_mo_398089.Proof.main_proof
