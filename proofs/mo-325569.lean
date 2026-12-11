import OMAStatements.S_mo_325569

open OMA.S_mo_325569

namespace OMA.P_mo_325569

open CategoryTheory Bicategory

universe u

lemma key {C : Type u} [Bicategory.{u,u} C] {a b z1 z2 z3 : C} {f g : a ⟶ b} (η : f ⟶ g)
    (q1 : b ⟶ z1) (q2 : z1 ⟶ z2) (q3 : z2 ⟶ z3) :
    η ▷ ((q1 ≫ q2) ≫ q3) = (α_ f (q1 ≫ q2) q3).inv ≫ ((α_ f q1 q2).inv ▷ q3) ≫
      (η ▷ q1 ▷ q2 ▷ q3) ≫ ((α_ g q1 q2).hom ▷ q3) ≫ (α_ g (q1 ≫ q2) q3).hom := by
  rw [whiskerRight_comp, whiskerRight_comp, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]

end OMA.P_mo_325569

open CategoryTheory Bicategory in
theorem OMA.solution : type_of% @OMA.S_mo_325569.main := by
  intro C _ _
  constructor
  · rintro ⟨⟨c0⟩, h2, h3, h4⟩ s
    cases s with
    | empty => exact fun d => ⟨⟨d, (c0 : C)⟩, rfl⟩
    | objects =>
      rintro ⟨a, b⟩
      obtain ⟨z, ⟨p, q⟩⟩ := h2 a b
      exact ⟨⟨(a, b), ⟨z, p, q⟩⟩, rfl⟩
    | arrows =>
      rintro ⟨a, b, f, g⟩
      obtain ⟨z, q, ⟨φ⟩⟩ := h3 a b f g
      exact ⟨⟨⟨a, b, f, g⟩, ⟨z, f ≫ q, q, Iso.refl _, φ.symm⟩⟩, rfl⟩
    | cells =>
      rintro ⟨a, b, f, g, α, β⟩
      obtain ⟨z1, q1, ⟨φ⟩⟩ := h3 a b f g
      obtain ⟨z2, q2, e1⟩ := h4 a z1 (f ≫ q1) (g ≫ q1) (α ▷ q1) φ.hom
      obtain ⟨z3, q3, e2⟩ := h4 a z2 ((f ≫ q1) ≫ q2) ((g ≫ q1) ≫ q2)
        (α ▷ q1 ▷ q2) (β ▷ q1 ▷ q2)
      have hiso : IsIso (α ▷ q1 ▷ q2 ▷ q3) := by
        rw [e1]; infer_instance
      have heq : α ▷ ((q1 ≫ q2) ≫ q3) = β ▷ ((q1 ≫ q2) ≫ q3) := by
        rw [OMA.P_mo_325569.key, OMA.P_mo_325569.key, e2]
      have hiso' : IsIso (α ▷ ((q1 ≫ q2) ≫ q3)) := by
        rw [OMA.P_mo_325569.key]; infer_instance
      refine ⟨⟨⟨a, b, f, g, α, β⟩, ⟨z3, g ≫ ((q1 ≫ q2) ≫ q3), (q1 ≫ q2) ≫ q3,
        asIso (α ▷ ((q1 ≫ q2) ≫ q3)), Iso.refl _, ⟨?_, ?_⟩⟩⟩, rfl⟩
      · simp
      · simp [heq]
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨⟨d, c⟩, -⟩ := h Shape.empty PUnit.unit
      exact ⟨c⟩
    · intro a b
      obtain ⟨⟨d, c⟩, hd⟩ := h Shape.objects ((a, b) : C × C)
      change d = _ at hd
      subst hd
      obtain ⟨z, p, q⟩ := c
      exact ⟨z, ⟨(p, q)⟩⟩
    · intro a b f g
      obtain ⟨⟨d, c⟩, hd⟩ := h Shape.arrows (⟨a, b, f, g⟩ : Σ a b : C, (a ⟶ b) × (a ⟶ b))
      change d = _ at hd
      subst hd
      obtain ⟨z, p, q, i, j⟩ := c
      exact ⟨z, q, ⟨i ≪≫ j.symm⟩⟩
    · intro a b f g α β
      obtain ⟨⟨d, c⟩, hd⟩ := h Shape.cells
        (⟨a, b, f, g, α, β⟩ : Σ (a b : C) (f g : a ⟶ b), (f ⟶ g) × (f ⟶ g))
      change d = _ at hd
      subst hd
      obtain ⟨z, p, q, i, j, ⟨h1, h2⟩⟩ := c
      exact ⟨z, q, (cancel_mono j.hom).1 (h1.trans h2.symm)⟩
