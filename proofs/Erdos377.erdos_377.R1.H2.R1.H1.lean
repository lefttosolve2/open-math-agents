import OMAReductions.R_Erdos377_erdos_377_R1_H2_R1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos377_erdos_377_R1_H2_R1.H1 := by
  refine ⟨2, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simp
  let S := (Icc 2 n).filter (fun p => p.Prime ∧ n < p^2)
  let M := fun p : ℕ => (range n).filter (fun i => p ∣ i + 1)
  -- Two distinct primes above √n cannot divide the same positive integer ≤ n.
  have hd : (S : Set ℕ).PairwiseDisjoint M := by
    intro p hp q hq hne
    obtain ⟨_, pp, sp⟩ := mem_filter.mp (show p ∈ S from hp)
    obtain ⟨_, pq, sqt⟩ := mem_filter.mp (show q ∈ S from hq)
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨hi, dpi⟩ := mem_filter.mp hi
    have hmul := ((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd
      dpi (mem_filter.mp hj).2
    have hle : p * q ≤ n := (Nat.le_of_dvd (Nat.succ_pos i) hmul).trans (mem_range.mp hi)
    rcases le_total p q with h | h
    · exact sp.not_ge ((show p^2 ≤ p*q by rw [sq]; exact Nat.mul_le_mul_left p h).trans hle)
    · exact sqt.not_ge ((show q^2 ≤ p*q by rw [sq]; exact Nat.mul_le_mul_right q h).trans hle)
  have count : ∑ p ∈ S, n / p ≤ n := by
    have sub : S.biUnion M ⊆ range n := by
      intro i hi
      obtain ⟨p, _, h⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp h).1
    have h := card_le_card sub
    rw [card_biUnion hd, card_range] at h
    simpa only [M, Nat.card_multiples] using h
  have size : S.card ≤ n := by
    apply le_trans (card_le_card (filter_subset _ _))
    rw [Nat.card_Icc]
    omega
  change ∑ p ∈ S, (1 : ℚ) / p ≤ ↑(2 : ℕ)
  apply le_of_mul_le_mul_right _ (show (0 : ℚ) < n by positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ S, (↑(n / p + 1 : ℕ) : ℚ) := by
      refine sum_le_sum fun p hp => ?_
      have pp := (mem_filter.mp hp).2.1.pos
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : (0 : ℚ) < p)]
      exact_mod_cast (Nat.lt_mul_div_succ n pp).le.trans_eq (Nat.mul_comm _ _)
    _ ≤ _ := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show ∑ p ∈ S, (n / p + 1) ≤ 2 * n by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, two_mul]
        exact Nat.add_le_add count size)
