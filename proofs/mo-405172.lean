import OMAStatements.S_mo_405172
open OMA.S_mo_405172
open CategoryTheory MonoidalCategory
universe v u
namespace OMAAux_S_mo_405172
-- qualify: Module
open CategoryTheory MonoidalCategory
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] (A : V) [MonObj A]
theorem main_aux : Wedge (A := A) (fun X => X.act) ∧
    ∀ (T : V) (b : (X : OMA.S_mo_405172.Module A) → (T ⊗ X.obj ⟶ X.obj)), Wedge b →
      ∃! k : T ⟶ A, ∀ X, k ▷ X.obj ≫ X.act = b X  := by
  refine ⟨fun X Y P f h => h, ?_⟩
  intro T b hb
  let R : OMA.S_mo_405172.Module A :=
    { obj := A, act := MonObj.mul, unit_act := MonObj.one_mul A, assoc_act := MonObj.mul_assoc A }
  let bR : T ⊗ A ⟶ A := b R
  have hk : ∀ X : OMA.S_mo_405172.Module A,
      ((ρ_ T).inv ≫ T ◁ MonObj.one ≫ bR) ▷ X.obj ≫ X.act = b X := by
    intro X
    have h : bR ▷ X.obj ≫ X.act = (α_ T A X.obj).hom ≫ T ◁ X.act ≫ b X :=
      hb R X X.obj X.act X.assoc_act
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, h,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, X.unit_act,
      triangle_assoc, inv_hom_whiskerRight_assoc]
  refine ⟨_, hk, fun k' hk' => ?_⟩
  have h : k' ▷ A ≫ MonObj.mul = bR := hk' R
  rw [← h, whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]
end OMAAux_S_mo_405172

theorem OMA.solution : type_of% @OMA.S_mo_405172.main := by exact @OMAAux_S_mo_405172.main_aux
