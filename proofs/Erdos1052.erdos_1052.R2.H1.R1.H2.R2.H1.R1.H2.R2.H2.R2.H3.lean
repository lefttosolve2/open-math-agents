import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2

/-!
# Step `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R2.H2.R2.H3`
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2.H3 := by
  intro n hn h2d hprod
  have hn0 : n ≠ 0 := hn.ne'
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn0⟩
  set e₂ := n.factorization 2
  set Podd := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
  set Modd := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
  have he₂_pos : 0 < e₂ := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2d
  have hprod_split : (1 + 2 ^ e₂) * Podd = 2 * n := by
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem] at hprod
    exact hprod
  have hn_split : 2 ^ e₂ * Modd = n := by
    have hfac := Nat.prod_primeFactors_pow_factorization hn0
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem] at hfac
    exact hfac.symm
  have h2pow_pos : 0 < 2 ^ e₂ := by positivity
  have hdiv : n / 2 ^ e₂ = Modd := by
    rw [← hn_split, Nat.mul_div_right Modd h2pow_pos]
  have heq : (2 ^ e₂ + 1) * Podd = 2 ^ (e₂ + 1) * Modd := by
    calc (2 ^ e₂ + 1) * Podd
        = (1 + 2 ^ e₂) * Podd := by ring
      _ = 2 * n := hprod_split
      _ = 2 * (2 ^ e₂ * Modd) := by rw [← hn_split]
      _ = 2 ^ (e₂ + 1) * Modd := by ring
  constructor
  · rw [hdiv]
    have hcop2 : Nat.Coprime (2 ^ e₂ + 1) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]
      obtain ⟨k, hk⟩ : ∃ k, e₂ = k + 1 := ⟨e₂ - 1, by omega⟩
      rw [hk, pow_succ]
      omega
    have hcop : Nat.Coprime (2 ^ e₂ + 1) (2 ^ (e₂ + 1)) := hcop2.pow_right (e₂ + 1)
    have hdvd : 2 ^ e₂ + 1 ∣ 2 ^ (e₂ + 1) * Modd := ⟨Podd, heq.symm⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  · have hModd_pos : 0 < Modd := by
      apply Finset.prod_pos
      intro p hp
      have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos
      exact pow_pos hp_pos _
    have hlt_mul : (2 ^ e₂ + 1) * Podd < (2 ^ e₂ + 1) * (2 * Modd) := by
      calc (2 ^ e₂ + 1) * Podd
          = 2 ^ (e₂ + 1) * Modd := heq
        _ = 2 ^ e₂ * (2 * Modd) := by ring
        _ < (2 ^ e₂ + 1) * (2 * Modd) := by nlinarith
    exact lt_of_mul_lt_mul_left hlt_mul (by positivity)
