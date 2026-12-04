import OMAStatements.S_mo_415363
import Mathlib

open scoped BigOperators
open CategoryTheory
open OMA.S_mo_415363

namespace H415363
universe w

theorem part1 (C : Type w) [Category.{w} C] (X : C) : ¬ HasRepresentableLifts C X := by
  intro h
  obtain ⟨Y, f, i, -, -⟩ := h X (Set (Σ Y : C, Y ⟶ X)) (fun _ => 𝟙 X)
  have inj : Function.Injective (fun s : Set (Σ Y : C, Y ⟶ X) => (⟨Y, i.symm s⟩ : Σ Y : C, Y ⟶ X)) := by
    intro s t hst
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hst
    exact i.symm.injective hst
  exact Function.cantor_injective _ inj

theorem part2 : HasRepresentableLifts (Type w)ᵒᵖ (Opposite.op (PUnit : Type w)) := by
  let ev : ∀ {Z : (Type w)ᵒᵖ}, (Z ⟶ Opposite.op (PUnit : Type w)) → Z.unop := fun a => a.unop PUnit.unit
  let elem : ∀ {Z : (Type w)ᵒᵖ}, Z.unop → (Z ⟶ Opposite.op (PUnit : Type w)) :=
    fun z => (TypeCat.ofHom (fun _ : PUnit => z)).op
  have ev_elem : ∀ {Z : (Type w)ᵒᵖ} (z : Z.unop), ev (elem z) = z := by
    intro Z z; rfl
  have elem_ev : ∀ {Z : (Type w)ᵒᵖ} (a : Z ⟶ Opposite.op (PUnit : Type w)), elem (ev a) = a := by
    intro Z a
    apply Quiver.Hom.unop_inj
    apply ConcreteCategory.hom_ext
    intro x
    cases x
    rfl
  have ev_comp : ∀ {W Z : (Type w)ᵒᵖ} (p : W ⟶ Z) (a : Z ⟶ Opposite.op (PUnit : Type w)),
      ev (p ≫ a) = p.unop (ev a) := by
    intro W Z p a
    show (p ≫ a).unop PUnit.unit = p.unop (a.unop PUnit.unit)
    rw [unop_comp, types_comp_apply]
  have ev_inj : ∀ {Z : (Type w)ᵒᵖ} (a b : Z ⟶ Opposite.op (PUnit : Type w)), ev a = ev b → a = b := by
    intro Z a b h
    rw [← elem_ev a, ← elem_ev b, h]
  intro A Y' f'
  let f : A ⟶ Opposite.op Y' := (TypeCat.ofHom (fun y : Y' => ev (f' y))).op
  have hf : ∀ y, f.unop y = ev (f' y) := fun y => rfl
  let i : (Opposite.op Y' ⟶ Opposite.op (PUnit : Type w)) ≃ Y' :=
    ⟨fun a => ev a, fun y => elem (Z := Opposite.op Y') y, fun a => elem_ev a, fun y => ev_elem (Z := Opposite.op Y') y⟩
  refine ⟨Opposite.op Y', f, i, fun a => ?_, fun Z g v' hv' => ?_⟩
  · apply ev_inj
    rw [ev_comp, hf]
    rfl
  · let v : Opposite.op Y' ⟶ Z := (TypeCat.ofHom (fun z : Z.unop => ev (v' (elem z)))).op
    have hv : ∀ z, v.unop z = ev (v' (elem z)) := fun z => rfl
    refine ⟨v, ⟨?_, fun a => ?_⟩, fun w ⟨_, hw2⟩ => ?_⟩
    · apply Quiver.Hom.unop_inj
      apply ConcreteCategory.hom_ext
      intro z
      rw [unop_comp, types_comp_apply, hv, hf]
      have := congrArg ev (hv' (elem z))
      rw [ev_comp, ev_comp, ev_elem, hf] at this
      exact this
    · apply ev_inj
      rw [ev_comp, hv, elem_ev]
    · apply Quiver.Hom.unop_inj
      apply ConcreteCategory.hom_ext
      intro z
      rw [hv]
      have := congrArg ev (hw2 (elem z))
      rw [ev_comp, ev_elem] at this
      exact this.symm

end H415363

theorem OMA.solution : type_of% @OMA.S_mo_415363.main := by
  exact ⟨fun C _ X => H415363.part1 C X, H415363.part2⟩
