import OMAStatements.S_arxiv_2110_08108

open Finset
open OMA.S_arxiv_2110_08108

namespace OMA.S_arxiv_2110_08108_Proof

private lemma requiredParts_pos (m : ℕ) {x : ℕ} (hx : x ∈ requiredParts m) : 0 < x := by
  simp only [requiredParts, Finset.mem_val, Finset.mem_Icc] at hx
  omega

private lemma requiredParts_le_succ (m : ℕ) : requiredParts m ≤ requiredParts (m + 1) := by
  rw [requiredParts, requiredParts]
  exact (Multiset.le_iff_subset (Finset.Icc 1 m).nodup).mpr fun x hx => by
    simp only [Finset.mem_val, Finset.mem_Icc] at hx ⊢
    omega

private lemma covers_subset_succ (n m : ℕ) : covers n (m + 1) ⊆ covers n m := by
  intro p hp
  simp only [covers, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact le_trans (requiredParts_le_succ m) hp

private lemma covers_card_eq (n m : ℕ) : (covers n m).card = shiftedPartitionCount n m := by
  classical
  unfold shiftedPartitionCount
  split_ifs with hle
  · let e : {p : Nat.Partition n // p ∈ covers n m} ≃
        Nat.Partition (n - (requiredParts m).sum) :=
      { toFun := fun ⟨p, hp⟩ =>
          have hsub : requiredParts m ≤ p.parts := by
            simpa [covers] using hp
          { parts := p.parts - requiredParts m
            parts_pos := fun hx =>
              p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self p.parts (requiredParts m)) hx)
            parts_sum := by
              have hsum : (p.parts - requiredParts m).sum + (requiredParts m).sum = n := by
                rw [← Multiset.sum_add, tsub_add_cancel_of_le hsub, p.parts_sum]
              exact Nat.eq_sub_of_add_eq hsum }
        invFun := fun q =>
          ⟨{ parts := q.parts + requiredParts m
             parts_pos := fun hx => by
               rcases Multiset.mem_add.mp hx with hq | hr
               · exact q.parts_pos hq
               · exact requiredParts_pos m hr
             parts_sum := by
               rw [Multiset.sum_add, q.parts_sum, Nat.sub_add_cancel hle] },
           by
             simp only [covers, Finset.mem_filter, Finset.mem_univ, true_and]
             exact Multiset.le_add_left _ _⟩
        left_inv := fun ⟨p, hp⟩ => by
          have hsub : requiredParts m ≤ p.parts := by
            simpa [covers] using hp
          apply Subtype.ext
          apply Nat.Partition.ext
          exact tsub_add_cancel_of_le hsub
        right_inv := fun q => by
          apply Nat.Partition.ext
          exact add_tsub_cancel_right q.parts (requiredParts m) }
    rw [← Fintype.card_coe (covers n m)]
    exact Fintype.card_congr e
  · have hempty : covers n m = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hsub : requiredParts m ≤ p.parts := by
        simpa [covers] using hp
      have hsum : (requiredParts m).sum ≤ n := by
        rw [← p.parts_sum, ← tsub_add_cancel_of_le hsub, Multiset.sum_add]
        exact Nat.le_add_left _ _
      exact hle hsum
    simp [hempty]

private lemma mexCount_add_eq (n m : ℕ) :
    mexCount n m + shiftedPartitionCount n (m + 1) = shiftedPartitionCount n m := by
  rw [mexCount, ← covers_card_eq n m, ← covers_card_eq n (m + 1)]
  exact Finset.card_sdiff_add_card_eq_card (covers_subset_succ n m)

private lemma shiftedPartitionCount_succ_self (n : ℕ) :
    shiftedPartitionCount n (n + 1) = 0 := by
  unfold shiftedPartitionCount
  have hgt : ¬ (requiredParts (n + 1)).sum ≤ n := by
    have hsub : ({n + 1} : Multiset ℕ) ≤ requiredParts (n + 1) :=
      Multiset.singleton_le.mpr (by simp [requiredParts])
    have hge : n + 1 ≤ (requiredParts (n + 1)).sum := by
      rw [← tsub_add_cancel_of_le hsub, Multiset.sum_add, Multiset.sum_singleton]
      omega
    omega
  simp [hgt]

end OMA.S_arxiv_2110_08108_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_08108.main := by
  intro n k hk z
  let a : ℕ → ℂ := fun m => (m : ℂ) ^ k * z ^ m
  let b : ℕ → ℂ := fun m => (shiftedPartitionCount n m : ℂ)
  have hm_cast : ∀ m : ℕ, (mexCount n m : ℂ) = b m - b (m + 1) := by
    intro m
    have h := OMA.S_arxiv_2110_08108_Proof.mexCount_add_eq n m
    have hc : (mexCount n m : ℂ) + b (m + 1) = b m := by
      simp only [b]
      exact_mod_cast h
    exact eq_sub_of_add_eq hc
  have htele : ∑ m ∈ range (n + 1), (a (m + 1) * b (m + 1) - a m * b m) = 0 := by
    rw [Finset.sum_range_sub (fun m => a m * b m) (n + 1)]
    have hb : b (n + 1) = 0 := by
      simp [b, OMA.S_arxiv_2110_08108_Proof.shiftedPartitionCount_succ_self]
    have ha : a 0 = 0 := by
      simp [a, zero_pow (Nat.pos_iff_ne_zero.mp hk)]
    simp [ha, hb]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have hterm :
      (∑ m ∈ range (n + 1),
        ((mexCount n m : ℂ) * ((m + 1 : ℕ) : ℂ) ^ k * z ^ (m + 1) -
          (((m + 1 : ℕ) : ℂ) ^ k * z ^ (m + 1) - (m : ℂ) ^ k * z ^ m) *
            (shiftedPartitionCount n m : ℂ))) =
        -(∑ m ∈ range (n + 1), (a (m + 1) * b (m + 1) - a m * b m)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hm_cast m]
    simp only [a, b, Nat.cast_add, Nat.cast_one]
    ring
  rw [hterm, htele, neg_zero]
