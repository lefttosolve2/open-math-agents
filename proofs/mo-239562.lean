import OMAStatements.S_mo_239562
import Mathlib

open Finset OMA.S_mo_239562

lemma OMA.wrec_mo239562 (m k : ℕ) (h : k ≤ m) :
    OMA.S_mo_239562.w m k = OMA.S_mo_239562.w (m+1) k + OMA.S_mo_239562.w (m+1) (k+1) := by
  unfold OMA.S_mo_239562.w
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show k + d + 1 - k = d + 1 by omega, show k + d + 1 - (k+1) = d by omega,
    show k + d - k = d by omega]
  push_cast [Nat.factorial_succ]
  field_simp
  ring

lemma OMA.one_mo239562 {P : Type*} [DecidableEq P] (v : Finset P → ℝ) (s : Finset P) (i j : P)
    (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    OMA.S_mo_239562.payoff v (insert j s) i - OMA.S_mo_239562.payoff v s i
      = OMA.S_mo_239562.edge v s i j := by
  unfold OMA.S_mo_239562.payoff OMA.S_mo_239562.edge
  rw [sum_powerset_insert hj, card_insert_of_notMem hj, ← sub_eq_zero, ← sum_add_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_eq_zero
  intro t ht
  have hts := mem_powerset.1 ht
  rw [card_insert_of_notMem (fun h => hj (hts h)), OMA.wrec_mo239562 _ _ (card_le_card hts)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_239562.main := by
  intro P _ v s i j hij hi hj
  refine ⟨OMA.one_mo239562 v s i j hij hi hj, ?_⟩
  rw [OMA.one_mo239562 v s j i hij.symm hj hi]
  unfold OMA.S_mo_239562.edge
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.insert_comm]; ring
