import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2

/-!
A prime `p` of `R` divides `n`, is not 2 and has exponent different from 1, so it is an odd
prime (hence at least 3) with exponent at least 2; the product of the odd numbers `p ^ e_p` is odd.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2.H2 := by
  intro n hn
  dsimp only
  have hmem : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpn, hn0⟩, hp2, hf⟩ := hp
    refine ⟨hpp, ?_, ?_⟩
    · have := hpp.two_le; omega
    · have := hpp.factorization_pos_of_dvd hn0 hpn; omega
  refine ⟨?_, hmem⟩
  refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one (fun p hp => ?_)
  obtain ⟨hpp, h3, -⟩ := hmem p hp
  exact (hpp.odd_of_ne_two (by omega)).pow
