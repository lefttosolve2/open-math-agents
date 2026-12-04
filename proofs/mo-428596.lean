import OMAStatements.S_mo_428596
import Mathlib

namespace OMA.X_mo_428596
open OMA.S_mo_428596

private abbrev Q := QuaternionGroup 2

private abbrev valid (x y : Q) : Prop :=
  x^2 ≠ 1 ∧ y^2 ≠ 1 ∧ y ≠ x ∧ y ≠ x⁻¹

private abbrev rel (x y a b : Q) : Prop :=
  a⁻¹ * b = x ∨ a⁻¹ * b = x⁻¹ ∨ a⁻¹ * b = y ∨ a⁻¹ * b = y⁻¹

private def side (x y a : Q) : Bool := decide (rel x y 1 a)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem adjacency :
    ∀ x y : Q, valid x y → ∀ a b : Q,
      (a ≠ b ∧ (rel x y a b ∨ rel x y b a)) ↔ side x y a ≠ side x y b := by decide

private theorem card_left :
    ∀ x y : Q, valid x y → Fintype.card {a : Q // side x y a = true} = 4 := by decide

private theorem card_right :
    ∀ x y : Q, valid x y → Fintype.card {a : Q // ¬side x y a = true} = 4 := by decide

private theorem quad_sq {x : Q} (h : orderOf x = 4) : x^2 ≠ 1 := by
  intro hsq
  have hd : 4 ∣ 2 := h ▸ orderOf_dvd_of_pow_eq_one hsq
  norm_num at hd

private theorem solve (x y : Q) (hx : orderOf x = 4) (hy : orderOf y = 4)
    (hxy : y ≠ x) (hxy' : y ≠ x⁻¹) :
    Nonempty (cayley x y ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  have h := And.intro (quad_sq hx) (And.intro (quad_sq hy) (And.intro hxy hxy'))
  let left := Fintype.equivFinOfCardEq (card_left x y h)
  let right := Fintype.equivFinOfCardEq (card_right x y h)
  let e := (Equiv.sumCongr left.symm right.symm).trans (Equiv.sumCompl (fun a => side x y a = true))
  have hleft (i : Fin 4) : side x y (e (Sum.inl i)) = true := (left.symm i).property
  have hright (i : Fin 4) : side x y (e (Sum.inr i)) = false :=
    Bool.eq_false_iff.mpr (right.symm i).property
  let i : completeBipartiteGraph (Fin 4) (Fin 4) ≃g cayley x y :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change (cayley x y).Adj (e a) (e b) ↔ _
        rw [cayley, SimpleGraph.fromRel_adj, adjacency x y h]
        cases a <;> cases b <;> simp [completeBipartiteGraph, hleft, hright] }
  exact ⟨i.symm⟩

end OMA.X_mo_428596

open OMA.X_mo_428596 in
theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  exact solve
