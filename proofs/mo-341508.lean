import OMAStatements.S_mo_341508
import Mathlib
namespace OMA.S_mo_341508
private def w {a b : Obj} : Path a b → ℤ
 | .nil _ => 0
 | .edge f => (a.cut (f.f 0)).val
 | .rev p => -w p
 | .join p q => w p + w q
private theorem invariant {a b} {p q : Path a b} (h : Homot p q) : w p = w q := by
  induction h with
  | triangle f g => exact (add_comm _ _).trans (f.pull (g.f 0)).symm
  | ident a => simp [w, idA, a.norm]
  | _ => simp_all [w] <;> omega
private def A : Obj := ⟨1, OrderHom.id, rfl⟩
private def B : Obj := ⟨0, OrderHom.const _ 0, rfl⟩
private def e (i : Fin 2) : Arr A B := ⟨OrderHom.const _ i, by intro j; change (i.val : ℤ) = 0 + i.val; simp⟩
end OMA.S_mo_341508
open OMA.S_mo_341508 in
theorem OMA.solution : type_of% @OMA.S_mo_341508.main := by
  refine ⟨A, (Path.edge (e 1)).join (Path.edge (e 0)).rev, fun h => ?_⟩
  have H := invariant h
  change (1 : ℤ) + -0 = 0 at H
  omega
