import OMAStatements.S_arxiv_2108_10498
import Mathlib

open OMA.S_arxiv_2108_10498

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_10498.main := by
  intro V R _ _ _ val m n _ _
  funext coeff S
  simp only [Function.comp, hollow]
  have : ∀ v w : V, (if v ∈ S ∧ val v = m then
      (if w ∈ S.erase v ∧ val w = n then coeff ((S.erase v).erase w) else 0) else 0) =
      (if w ∈ S ∧ val w = n then
      (if v ∈ S.erase w ∧ val v = m then coeff ((S.erase w).erase v) else 0) else 0) := by
    intro v w
    by_cases hvw : v = w
    · subst hvw; simp
    · simp only [Finset.mem_erase, Finset.erase_right_comm (s := S) (a := v) (b := w)]
      by_cases h1 : v ∈ S ∧ val v = m <;> by_cases h2 : w ∈ S ∧ val w = n <;>
        simp [h1, h2, hvw, Ne.symm hvw]
  calc (∑ v, if v ∈ S ∧ val v = m then ∑ w, (if w ∈ S.erase v ∧ val w = n then coeff ((S.erase v).erase w) else 0) else 0)
      = ∑ v, ∑ w, (if v ∈ S ∧ val v = m then
      (if w ∈ S.erase v ∧ val w = n then coeff ((S.erase v).erase w) else 0) else 0) := by
        apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp
    _ = ∑ v, ∑ w, (if w ∈ S ∧ val w = n then
      (if v ∈ S.erase w ∧ val v = m then coeff ((S.erase w).erase v) else 0) else 0) := by
        simp only [this]
    _ = ∑ w, ∑ v, (if w ∈ S ∧ val w = n then
      (if v ∈ S.erase w ∧ val v = m then coeff ((S.erase w).erase v) else 0) else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro w _; split_ifs <;> simp
