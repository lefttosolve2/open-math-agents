import OMAStatements.S_mo_405172
import Mathlib
open CategoryTheory MonoidalCategory OMA.S_mo_405172
universe v u
private abbrev reg {V : Type u} [Category.{v} V] [MonoidalCategory V] (A : V) [MonObj A] : OMA.S_mo_405172.Module A :=
  ⟨A, MonObj.mul, MonObj.one_mul A, MonObj.mul_assoc A⟩
theorem OMA.solution : type_of% @OMA.S_mo_405172.main := by
  intro V c m A a
  refine ⟨fun _ _ _ _ h => h, ?_⟩
  intro T b hb
  let k := (ρ_ T).inv ≫ T ◁ (MonObj.one : 𝟙_ V ⟶ A) ≫ b (reg A)
  refine ⟨k, ?_, ?_⟩
  · intro X
    have h := hb (reg A) X X.obj X.act X.assoc_act
    change b (reg A) ▷ X.obj ≫ X.act = (α_ T A X.obj).hom ≫ T ◁ X.act ≫ b X at h
    simp only [k, comp_whiskerRight, Category.assoc]
    rw [h, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, X.unit_act, triangle_assoc]
    simp
  · intro y hy
    have h := hy (reg A)
    change y ▷ A ≫ MonObj.mul = b (reg A) at h
    change y = (ρ_ T).inv ≫ T ◁ MonObj.one ≫ b (reg A)
    rw [← h, whisker_exchange_assoc, MonObj.mul_one]
    simp
