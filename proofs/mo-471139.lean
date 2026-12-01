import OMAStatements.S_mo_471139
import Mathlib

open OMA.S_mo_471139

lemma ce_one : countExcedance 1 = 1 := by
  simp only [countExcedance, Nat.size_one]
  decide +kernel

lemma ce_two : countExcedance 2 = 3 := by
  have h : Nat.size 2 = 2 :=
    le_antisymm (Nat.size_le.2 (by norm_num)) (Nat.lt_size.2 (by norm_num : 2^1 ≤ 2))
  simp only [countExcedance, h]
  decide +kernel

lemma ce_three : countExcedance 3 = 1 := by
  have h : Nat.size 3 = 2 :=
    le_antisymm (Nat.size_le.2 (by norm_num)) (Nat.lt_size.2 (by norm_num : 2^1 ≤ 3))
  simp only [countExcedance, h]
  decide +kernel

lemma wt_a : weight 2 0 0 = 1 := by
  norm_num [weight]

lemma wt_b : weight 1 1 1 = 0 := by
  norm_num [weight]

lemma wt_c : weight 1 1 0 = 1 := by
  norm_num [weight]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471139.main) := by
  intro h
  have h1 := h 0 1 1 1 0 one_pos one_pos
  simp only [proposal, rowSum, coefficient, shifted, block, Finset.sum_range_succ,
    Finset.sum_range_zero] at h1
  norm_num [Nat.size_zero, wt_a, wt_b, wt_c, ce_one, ce_two, ce_three] at h1
