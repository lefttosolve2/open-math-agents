import OMAReductions.R_Erdos1106_erdos_1106_parts_ii_R1

-- Step Erdos1106.erdos_1106.parts.ii.R1.H1: hypothesis H1 of reduction Erdos1106.erdos_1106.parts.ii.R1
-- Credit: @xor2k

open Nat Finset Filter
open scoped Classical

private lemma partitionNumber_pos (i : ℕ) : 0 < Nat.partitionNumber i := by
  unfold Nat.partitionNumber
  rw [Fintype.card_pos_iff]
  refine ⟨⟨Multiset.replicate i 1, fun {x} hx => ?_, by simp⟩⟩
  rw [(Multiset.mem_replicate.mp hx).2]
  exact Nat.one_pos

theorem OMA.solution : OMA.R_Erdos1106_erdos_1106_parts_ii_R1.H1 := by
  rintro ⟨N, hN⟩
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  obtain ⟨S, hScard, hS⟩ := hN n hn
  have hprod_ne : ∏ i ∈ Finset.Icc 1 n, Nat.partitionNumber i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (partitionNumber_pos i).ne'
  have hsub : S ⊆ (∏ i ∈ Finset.Icc 1 n, Nat.partitionNumber i).primeFactors := by
    intro p hp
    obtain ⟨hprime, i, hi1, hin, hdvd⟩ := hS p hp
    have hdvd_prod : p ∣ ∏ j ∈ Finset.Icc 1 n, Nat.partitionNumber j :=
      dvd_trans hdvd (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hi1, hin⟩))
    exact Nat.mem_primeFactors.mpr ⟨hprime, hdvd_prod, hprod_ne⟩
  exact lt_of_lt_of_le hScard (Finset.card_le_card hsub)
