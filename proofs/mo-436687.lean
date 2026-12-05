import OMAStatements.S_mo_436687
import Mathlib

/-!
The statement fails when there are no variables. Take one row, no variables and the constant
polynomial one: the degree hypothesis is vacuous, but a factorisation of width at most zero is
a product through a zero-dimensional space, hence the zero matrix, which is not the given
nonzero column.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436687.main) := by
  intro h
  obtain ⟨r, hr, a, b, hab, -⟩ :=
    h ℚ 1 0 Nat.zero_lt_one (fun _ _ => 1) (fun _ j => j.elim0)
  have hr0 : r = 0 := Nat.le_zero.1 hr
  subst hr0
  have h00 := congrFun (congrFun hab 0) 0
  rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty] at h00
  exact zero_ne_one h00
