import OMAStatements.S_mo_193710
import Mathlib
open Finset
open OMA.S_mo_193710

private lemma indprod {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] : (if ∀ i, p i then (1:ℤ) else 0) = ∏ i, (if p i then 1 else 0) := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]

theorem OMA.solution : type_of% @OMA.S_mo_193710.main := by
  classical
  intro m n k l u hlu
  apply sum_congr rfl
  intro s hs
  unfold fullRookCount
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [indprod]
  let a := fun i : s => if (r i).val < (l i).val then (1:ℤ) else 0
  let b := fun i : s => if (r i).val < (u i).val then (1:ℤ) else 0
  have hh (i : s) : (if (l i).val ≤ (r i).val ∧ (r i).val < (u i).val then (1:ℤ) else 0) = -a i + b i := by
    have hh' := Fin.le_iff_val_le_val.mp (hlu i)
    dsimp [a,b]; split_ifs <;> omega
  trans ∏ i, (-a i + b i)
  · apply prod_congr rfl
    intro i _
    have h := hh i
    split_ifs at * <;> simp_all
  rw [prod_add]
  apply sum_congr rfl
  intro t ht
  rw [indprod]
  have ht' := mem_powerset.mp ht
  have hn (i : s) : -a i = (-1) * a i := by ring
  simp only [hn, prod_mul_distrib, prod_const, mul_assoc]
  congr 1
  symm
  conv_lhs => rw [← prod_sdiff ht']
  rw [mul_comm]
  congr 1 <;> apply prod_congr rfl <;> intro i hi
  · simp [hi,a]
  · simp [((mem_sdiff.mp hi).2),b]
