import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2

/-! The repeated odd primes of n are primes at least 3 with exponent at least 2, and their prime-power product is odd. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2.H2 := by
  intro n _
  have mem : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hpf, h2, h1⟩ := Finset.mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors hpf
    have pos : 0 < n.factorization p :=
      pr.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hpf).2.2
        (Nat.dvd_of_mem_primeFactors hpf)
    have := pr.two_le
    exact ⟨pr, by omega, by omega⟩
  have hodd : Odd (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p) := by
    apply Finset.prod_induction _ (fun x => Odd x) (fun x y hx hy => hx.mul hy) odd_one
    intro p hp
    obtain ⟨pr, h3, _⟩ := mem p hp
    exact (pr.odd_of_ne_two (by omega)).pow
  exact ⟨hodd, mem⟩
