import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

namespace Erdos1052R4H2Proof

private lemma pow_mod_five_of_mod_four_eq_two {p e : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3)
    (he : e % 4 = 2) : p ^ e % 5 = 4 := by
  have heq : e = 4 * (e / 4) + 2 := by omega
  rw [Nat.pow_mod]
  rcases hp with h2 | h3
  · rw [h2, heq, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  · rw [h3, heq, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num

private lemma pow_mod_five_of_mod_five_eq_four_odd {p e : ℕ} (hp : p % 5 = 4)
    (he : e % 2 = 1) : p ^ e % 5 = 4 := by
  have heq : e = 2 * (e / 2) + 1 := by omega
  rw [Nat.pow_mod, hp, heq, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

end Erdos1052R4H2Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2 := by
  intro n _hUP hn5 hno4 p hp_mem
  have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp_mem).1
  have hp_pf : p ∈ n.primeFactors := (Finset.mem_erase.mp hp_mem).2
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
  have hp5 : p ≠ 5 := by
    intro h; subst h; exact hn5 hp_dvd
  set e := n.factorization p
  have hpe_ne4 : p ^ e % 5 ≠ 4 := hno4 p hp_pf hp2
  refine ⟨?_, ?_, ?_⟩
  · have hp_odd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp2
      · exact hodd
    have hpe_odd : p ^ e % 2 = 1 := by
      rw [Nat.pow_mod, hp_odd, one_pow]
      norm_num
    have h5_not_dvd_p : ¬ 5 ∣ p := by
      intro hdvd
      rcases hp_prime.eq_one_or_self_of_dvd 5 hdvd with h1 | h5p
      · omega
      · exact hp5 h5p.symm
    have h5_not_dvd_pe : ¬ 5 ∣ p ^ e := by
      intro hdvd
      exact h5_not_dvd_p (Nat.prime_five.dvd_of_dvd_pow hdvd)
    have hpe_ne0 : p ^ e % 5 ≠ 0 := by
      rwa [Nat.dvd_iff_mod_eq_zero] at h5_not_dvd_pe
    omega
  · intro hp23 he2
    exact hpe_ne4 (Erdos1052R4H2Proof.pow_mod_five_of_mod_four_eq_two hp23 he2)
  · intro hp4
    rw [Nat.even_iff]
    by_contra hne
    have hodd : e % 2 = 1 := by omega
    exact hpe_ne4 (Erdos1052R4H2Proof.pow_mod_five_of_mod_five_eq_four_odd hp4 hodd)
