import OMAStatements.S_mo_4672
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hp
  have hd1 : (p - C a).natDegree = p.natDegree := natDegree_sub_C
  have hd2 : (p + C a).natDegree = p.natDegree := natDegree_add_C
  have hne1 : p - C a ≠ 0 := fun h => by rw [h] at hd1; simp at hd1; omega
  have hne2 : p + C a ≠ 0 := fun h => by rw [h] at hd2; simp at hd2; omega
  have hsub : {x : ℝ | |p.eval x| = a} ⊆
      ↑((p - C a).roots.toFinset ∪ (p + C a).roots.toFinset) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots hne1, mem_roots hne2, IsRoot, eval_sub, eval_add, eval_C]
    rcases abs_eq_abs.mp (show |p.eval x| = |a| from by
      rw [hx]; exact (abs_of_nonneg (hx ▸ abs_nonneg _)).symm) with h | h
    · left; linarith
    · right; linarith
  calc Set.ncard {x : ℝ | |p.eval x| = a}
      ≤ Set.ncard (↑((p - C a).roots.toFinset ∪ (p + C a).roots.toFinset) : Set ℝ) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((p - C a).roots.toFinset ∪ (p + C a).roots.toFinset).card := Set.ncard_coe_finset _
    _ ≤ (p - C a).roots.toFinset.card + (p + C a).roots.toFinset.card := Finset.card_union_le _ _
    _ ≤ (p - C a).roots.card + (p + C a).roots.card :=
        Nat.add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
    _ ≤ (p - C a).natDegree + (p + C a).natDegree :=
        Nat.add_le_add (card_roots' _) (card_roots' _)
    _ = 2 * p.natDegree := by rw [hd1, hd2]; ring
