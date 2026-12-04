import OMAReductions.R_OeisA38098_conjecture2_R2_H3_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_OeisA38098_conjecture2_R2_H3_R1.H2 := by
  intro n
  have hle : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
  rw [← Nat.primesLE_card_eq_primeCounting (n ^ 2),
    ← Nat.primesLE_card_eq_primeCounting ((n + 1) ^ 2),
    Nat.primesLE_eq_filter_Ioc_zero (n ^ 2),
    Nat.primesLE_eq_filter_Ioc_zero ((n + 1) ^ 2),
    ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le (n ^ 2)) hle, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.disjoint_left.mpr (by
    intro x hx hy
    simp only [Finset.mem_Ioc] at hx hy
    omega))
