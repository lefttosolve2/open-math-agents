import OMAStatements.S_mo_165782
import Mathlib

open OMA.S_mo_165782 in
theorem OMA.solution : type_of% @OMA.S_mo_165782.main := by
  intro P L _ _ _ _ line h3 H
  have key : ∀ l : L, ((line l ∩ H).card = 1 ∨ line l ⊆ H) ↔
      (∑ v ∈ line l, (if v ∈ H then (0 : ZMod 2) else 1)) = 0 := by
    intro l
    have hs : (∑ v ∈ line l, (if v ∈ H then (0 : ZMod 2) else 1)) =
        (((line l \ H).card : ℕ) : ZMod 2) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sdiff_eq_filter]
    have hc := Finset.card_sdiff_add_card_inter (line l) H
    rw [h3 l] at hc
    have hsub : line l ⊆ H ↔ (line l ∩ H).card = 3 := by
      constructor
      · intro h
        rw [Finset.inter_eq_left.mpr h, h3 l]
      · intro h
        have : line l ∩ H = line l :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3 l, h])
        exact Finset.inter_eq_left.mp this
    rw [hs, ZMod.natCast_eq_zero_iff, hsub]
    omega
  show (∀ l : L, ((line l ∩ H).card = 1 ∨ line l ⊆ H)) ↔
    ∀ l : L, (∑ v ∈ line l, (if v ∈ H then (0 : ZMod 2) else 1)) = 0
  exact forall_congr' key
