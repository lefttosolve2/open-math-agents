import OMAStatements.S_mo_359364
import Mathlib

/-!
Extension closure comes from the two long exact sequences of `Ext`: a class in the middle term
maps to zero in the third term, so it comes from the first term, where it is zero. For a
retract, a class is its own composite with the identity `i ≫ r`, and that composite passes
through an `Ext` group of the larger object, which vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_359364.main := by
  intro R _ M
  refine ⟨fun S hS h1 h3 => ⟨subsingleton_of_forall_eq 0 fun x => ?_,
    subsingleton_of_forall_eq 0 fun x => ?_⟩, fun X Y r hY =>
    ⟨subsingleton_of_forall_eq 0 fun x => ?_, subsingleton_of_forall_eq 0 fun x => ?_⟩⟩
  · obtain ⟨x₁, rfl⟩ := CategoryTheory.Abelian.Ext.covariant_sequence_exact₂ M hS x
      (@Subsingleton.elim _ h3.1 _ _)
    rw [@Subsingleton.elim _ h1.1 x₁ 0, CategoryTheory.Abelian.Ext.zero_comp]
  · obtain ⟨x₃, rfl⟩ := CategoryTheory.Abelian.Ext.contravariant_sequence_exact₂ hS M x
      (@Subsingleton.elim _ h1.2 _ _)
    rw [@Subsingleton.elim _ h3.2 x₃ 0, CategoryTheory.Abelian.Ext.comp_zero]
  · have e : x = (x.comp (CategoryTheory.Abelian.Ext.mk₀ r.i) (add_zero 1)).comp
        (CategoryTheory.Abelian.Ext.mk₀ r.r) (add_zero 1) := by
      rw [CategoryTheory.Abelian.Ext.comp_assoc_of_third_deg_zero, CategoryTheory.Abelian.Ext.mk₀_comp_mk₀, r.retract,
        CategoryTheory.Abelian.Ext.comp_mk₀_id]
    rw [e, @Subsingleton.elim _ hY.1 (x.comp (CategoryTheory.Abelian.Ext.mk₀ r.i) (add_zero 1)) 0,
      CategoryTheory.Abelian.Ext.zero_comp]
  · have e : x = (CategoryTheory.Abelian.Ext.mk₀ r.i).comp
        ((CategoryTheory.Abelian.Ext.mk₀ r.r).comp x (zero_add 1)) (zero_add 1) := by
      rw [CategoryTheory.Abelian.Ext.mk₀_comp_mk₀_assoc, r.retract, CategoryTheory.Abelian.Ext.mk₀_id_comp]
    rw [e, @Subsingleton.elim _ hY.2 ((CategoryTheory.Abelian.Ext.mk₀ r.r).comp x (zero_add 1)) 0,
      CategoryTheory.Abelian.Ext.comp_zero]
