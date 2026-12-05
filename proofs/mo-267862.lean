import OMAStatements.S_mo_267862
import Mathlib

open OMA.S_mo_267862

private def w : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2

private def X : M := !![1,1,0; 0,1,0; 0,0,1]

private def Y : M := !![1,0,0; 0,1,1; 0,0,1]

private lemma hyy : Y * Y = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private lemma hx : InBoth w X := by
  unfold InBoth Upper
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  decide +revert   

private lemma hy : Upper Y := by
  unfold Upper
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  decide

theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  refine ⟨w, X, Y, Y, hx, hy, hyy, hyy, ?_⟩
  intro h
  have he := h.2.2 1 0 (by decide)
  exact (by decide : (Y * X * Y) (w 1) (w 0) ≠ 0) he
