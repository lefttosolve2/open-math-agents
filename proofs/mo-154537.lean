import OMAStatements.S_mo_154537
import Mathlib.Tactic

namespace OMA.P_mo_154537

open OMA.S_mo_154537

private def addShape {r : ℕ} (a b : Shape r) : Shape r :=
  ⟨fun i => a.val i + b.val i, fun _ _ hij => Nat.add_le_add (a.property hij) (b.property hij)⟩

private lemma lr_addShape {r : ℕ} (a b : Shape r) : LR a b (addShape a b) := by
  refine ⟨fun i => Nat.le_add_right _ _, ?_⟩
  let e : Copies b ≃ Boxes a (addShape a b) :=
    { toFun := fun x => ⟨(x.1, a.val x.1 + x.2.val),
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left x.2.isLt _⟩⟩
      invFun := fun y => ⟨y.val.1, ⟨y.val.2 - a.val y.val.1, by
        have h1 := y.property.1
        have h2 := y.property.2
        dsimp [addShape] at h2
        omega⟩⟩
      left_inv := fun ⟨i, ⟨k, hk⟩⟩ => by
        simp
      right_inv := fun ⟨⟨i, m⟩, h1, h2⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp only at h1 ⊢
          omega }
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x y hrow _
    exact le_of_eq hrow
  · intro x y hrow _
    exact hrow
  · intro i j hij k
    left
    change i < j
    exact Fin.lt_def.mpr (by omega)

lemma main_proof : type_of% @OMA.S_mo_154537.main := by
  intro r hr a bs
  induction bs generalizing a with
  | nil =>
    exact ⟨a, rfl, by simp⟩
  | cons b bs ih =>
    obtain ⟨d, hsup, hle⟩ := ih (addShape a b)
    refine ⟨d, ⟨addShape a b, lr_addShape a b, hsup⟩, ?_⟩
    simp only [List.map_cons, List.sum_cons, addShape] at hle ⊢
    omega

end OMA.P_mo_154537

theorem OMA.solution : type_of% @OMA.S_mo_154537.main :=
  OMA.P_mo_154537.main_proof
