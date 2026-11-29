import OMAReductions.R_Erdos1106_erdos_1106_parts_ii_R1

-- Credit: @Oceanswave
/-! Partition positivity and prime-witness bridge (`Erdos1106.erdos_1106.parts.ii.R1.H1`). -/

open Nat Finset Filter Topology
open scoped Classical

private lemma partitionNumber_pos (i : ℕ) : 0 < Nat.partitionNumber i := by
  unfold Nat.partitionNumber
  have : Nonempty (Nat.Partition i) :=
    ⟨{ parts := Multiset.replicate i 1
       parts_pos := fun hx => by
         rw [Multiset.mem_replicate] at hx
         omega
       parts_sum := by simp }⟩
  exact Fintype.card_pos

theorem OMA.solution : OMA.R_Erdos1106_erdos_1106_parts_ii_R1.H1 := by
  rintro ⟨N, hN⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨S, hScard, hS⟩ := hN n hn
  have hprod_ne : ∏ i ∈ Finset.Icc 1 n, Nat.partitionNumber i ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact (partitionNumber_pos i).ne'
  have hsub : S ⊆ (∏ i ∈ Finset.Icc 1 n, Nat.partitionNumber i).primeFactors := by
    intro p hp
    obtain ⟨hp_prime, i, hi1, hin, hidvd⟩ := hS p hp
    have hi_mem : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi1, hin⟩
    have hpdvd : p ∣ ∏ j ∈ Finset.Icc 1 n, Nat.partitionNumber j :=
      hidvd.trans (Finset.dvd_prod_of_mem _ hi_mem)
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hpdvd, hprod_ne⟩
  exact hScard.trans_le (Finset.card_le_card hsub)
