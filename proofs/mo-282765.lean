-- Upstream: statements/mo-282765.lean (declaration OMA.S_mo_282765.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_282765
import Mathlib

universe u

open CategoryTheory in
theorem SB282765.key :
    OMA.S_mo_282765.Operations.{u} ∧ OMA.S_mo_282765.AllCategories.{u} := by
  have surj : Function.Surjective (fun C : Cat.{u, u} => (C : Type u)) := fun X =>
    ⟨Cat.of (InducedCategory (Discrete X) Discrete.mk), rfl⟩
  have ncat : ¬ Small.{u} Cat.{u, u} := fun h =>
    not_small_type.{u, u} (small_of_surjective surj)
  refine ⟨⟨fun X => ⟨ULift.{u + 1} X, ⟨Equiv.ulift.symm⟩⟩, fun P => ⟨{X : Type u // P X}, Subtype.val,
    Subtype.val_injective, fun X => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨X, h⟩, rfl⟩⟩⟩,
    fun X P F r => ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    fun X Y f hf => ⟨Function.surjInv hf, Function.injective_surjInv hf,
      funext (Function.surjInv_eq hf)⟩⟩, fun X _ => ⟨Cat.of X, rfl⟩, fun C D =>
    ⟨fun f g h => Cat.Hom.ext h, fun F => ⟨F.toCatHom, rfl⟩⟩, fun C => rfl,
    fun C D E f g => rfl, ⟨Cat.of (ULiftHom.{u + 1} Cat.{u, u}), ⟨ULiftHom.equiv⟩⟩,
    ⟨inferInstance, ncat⟩, inferInstance, fun h => ncat (small_of_surjective
      (f := fun a : OMA.S_mo_282765.Arrows.{u} => a.1) fun C => ⟨⟨C, C, 𝟙 C⟩, rfl⟩)⟩

theorem OMA.solution : type_of% @OMA.S_mo_282765.main := SB282765.key
