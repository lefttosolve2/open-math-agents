import OMAStatements.S_mo_424136
import Mathlib

namespace OMA.P424136

open Multiset

theorem decompB {n : ℕ} (p : n.Partition) (hp : ∀ i ∈ p.parts, i ≤ 2) :
    p.parts = replicate (count 1 p.parts) 1 + replicate (count 2 p.parts) 2 := by
  ext a
  rw [count_add, count_replicate, count_replicate]
  by_cases h1 : a = 1
  · subst h1
    simp
  by_cases h2 : a = 2
  · subst h2
    simp
  rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  apply count_eq_zero.mpr
  intro hm
  have h3 := p.parts_pos hm
  have h4 := hp a hm
  omega

theorem sumB {n : ℕ} (p : n.Partition) (hp : ∀ i ∈ p.parts, i ≤ 2) :
    count 1 p.parts + 2 * count 2 p.parts = n := by
  have h := p.parts_sum
  rw [decompB p hp] at h
  simp [sum_replicate] at h
  omega

def pB (n k : ℕ) : n.Partition :=
  Nat.Partition.ofSums n (replicate (min k (n / 2)) 2 + replicate (n - 2 * min k (n / 2)) 1)
    (by simp [sum_replicate]; omega)

theorem B_card (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 2)).card = n / 2 + 1 := by
  rw [← Finset.card_range (n / 2 + 1)]
  apply Finset.card_nbij' (fun p => count 2 p.parts) (pB n)
  · intro p hp
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    apply Finset.mem_coe.mpr
    apply Finset.mem_range.mpr
    have := sumB p hp'
    dsimp only
    omega
  · intro k _
    apply Finset.mem_coe.mpr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i hi
    simp only [pB, Nat.Partition.ofSums_parts, mem_filter, mem_add, mem_replicate] at hi
    omega
  · intro p hp
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hs := sumB p hp'
    apply Nat.Partition.ext
    simp only [pB, Nat.Partition.ofSums_parts]
    rw [show min (count 2 p.parts) (n / 2) = count 2 p.parts by omega,
      show n - 2 * count 2 p.parts = count 1 p.parts by omega]
    rw [filter_eq_self.mpr (by
      intro a ha
      simp only [mem_add, mem_replicate] at ha
      omega)]
    conv_rhs => rw [decompB p hp']
    rw [add_comm]
  · intro k hk
    have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
    simp only [pB, Nat.Partition.ofSums_parts]
    rw [count_filter_of_pos (by norm_num), count_add, count_replicate_self, count_replicate]
    simp only [show (1 : ℕ) ≠ 2 by norm_num, if_false, add_zero]
    omega

def pA (n k : ℕ) : n.Partition :=
  Nat.Partition.ofSums n {min k (n / 2), n - min k (n / 2)} (by simp; omega)

def fA {n : ℕ} (p : n.Partition) : ℕ := if card p.parts = 2 then n - p.parts.sup else 0

theorem A_card (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => card p.parts ≤ 2)).card = n / 2 + 1 := by
  rw [← Finset.card_range (n / 2 + 1)]
  apply Finset.card_nbij' fA (pA n)
  · intro p _
    apply Finset.mem_coe.mpr
    apply Finset.mem_range.mpr
    unfold fA
    split_ifs with h2
    · obtain ⟨a, b, hab⟩ := card_eq_two.mp h2
      have hs := p.parts_sum
      rw [hab] at hs ⊢
      simp at hs ⊢
      omega
    · omega
  · intro k _
    apply Finset.mem_coe.mpr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [pA, Nat.Partition.ofSums_parts]
    exact (card_le_card (filter_le _ _)).trans (by simp)
  · intro p hp
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hs := p.parts_sum
    have hpos : ∀ i ∈ p.parts, 0 < i := fun i hi => p.parts_pos hi
    apply Nat.Partition.ext
    obtain h | h | h : card p.parts = 0 ∨ card p.parts = 1 ∨ card p.parts = 2 := by omega
    · have hfa : fA p = 0 := by
        unfold fA
        rw [if_neg (by omega)]
      rw [hfa]
      have h0 := card_eq_zero.mp h
      rw [h0] at hs
      simp at hs
      subst hs
      simp only [pA, Nat.Partition.ofSums_parts, h0]
      simp
    · have hfa : fA p = 0 := by
        unfold fA
        rw [if_neg (by omega)]
      rw [hfa]
      obtain ⟨a, ha⟩ := card_eq_one.mp h
      have ha0 : a ≠ 0 := (hpos a (by rw [ha]; exact mem_singleton_self a)).ne'
      rw [ha] at hs
      simp at hs
      subst hs
      simp only [pA, Nat.Partition.ofSums_parts, ha]
      simp [ha0, filter_singleton]
    · obtain ⟨a, b, hab⟩ := card_eq_two.mp h
      have ha0 : 0 < a := hpos a (by rw [hab]; simp)
      have hb0 : 0 < b := hpos b (by rw [hab]; simp)
      rw [hab] at hs
      simp at hs
      have hfa : fA p = min a b := by
        unfold fA
        rw [if_pos h, hab]
        simp
        omega
      rw [hfa]
      simp only [pA, Nat.Partition.ofSums_parts, hab]
      rw [show min (min a b) (n / 2) = min a b by omega, show n - min a b = max a b by omega]
      rw [filter_eq_self.mpr (by
        intro x hx
        simp only [Multiset.insert_eq_cons, mem_cons, mem_singleton] at hx
        omega)]
      rcases le_total a b with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, pair_comm]
  · intro k hk
    have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
    have hk2 : min k (n / 2) = k := by omega
    simp only [fA, pA, Nat.Partition.ofSums_parts, hk2]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hne : card (filter (· ≠ 0) ({0, n - 0} : Multiset ℕ)) ≠ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [filter_singleton]
        · simp [hn.ne', filter_singleton]
      rw [if_neg hne]
    · have hf : filter (· ≠ 0) ({k, n - k} : Multiset ℕ) = {k, n - k} :=
        filter_eq_self.mpr (by
          intro a ha
          simp only [Multiset.insert_eq_cons, mem_cons, mem_singleton] at ha
          omega)
      rw [hf, if_pos (by simp)]
      simp
      omega

end OMA.P424136

open OMA.P424136 in
theorem OMA.solution : type_of% @OMA.S_mo_424136.main := by
  intro n
  rw [A_card, B_card]
