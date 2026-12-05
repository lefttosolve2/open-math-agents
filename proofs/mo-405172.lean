import OMAStatements.S_mo_405172
import Mathlib

/-!
Part 1 is a tautology. For part 2, let R be the regular module (A acting on itself by mul).
The unique k is the composite of the inverse right unitor, T ◁ one and b R. Existence uses
the wedge condition at (R, X, X.obj, X.act), the unit axiom of X and the triangle identity;
uniqueness uses the wedge equation at R, whisker exchange and the right unit law of A.
-/

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_405172.main := by
  intro V _ _ A _
  let R : OMA.S_mo_405172.Module A :=
    ⟨A, MonObj.mul, MonObj.one_mul A, MonObj.mul_assoc A⟩
  refine ⟨fun X Y P f h => h, fun T b hb => ⟨(ρ_ T).inv ≫ T ◁ MonObj.one ≫ b R, ?_, ?_⟩⟩
  · intro X
    have hX := hb R X X.obj X.act X.assoc_act
    dsimp only [R] at hX ⊢
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hX,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, X.unit_act,
      triangle_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  · intro k' hk'
    have h := hk' R
    dsimp only [R] at h ⊢
    rw [← h, whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]
