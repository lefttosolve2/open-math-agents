import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1.H2 := by
  intro n hn hd
  let a := n.factorization 3
  let q := 3 ^ a
  let m := n / q
  let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  change ¬ 3 ∣ m ∧ s < 2 * m ∧ s = q * (2 * m - s)
  have hp : Nat.Prime 3 := by decide
  have hn0 := hn.2.ne'
  have hm : 0 < m := Nat.ordCompl_pos 3 hn0
  have hsplit : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hc : Nat.Coprime q m := (Nat.coprime_ordCompl hp hn0).pow_left a
  have ha : a ≠ 0 := (hp.factorization_pos_of_dvd hn0 hd).ne'
  have balance := usig_mul_of_coprime hc
  rw [hsplit, usig_of_perfect hn, usig_eq_prod hm.ne'] at balance
  change 2 * n = (∑ d ∈ (3 ^ a).divisors, if Nat.Coprime d (3 ^ a / d) then d else 0) * s at balance
  rw [usig_prime_pow hp ha, ← hsplit] at balance
  change 2 * (q * m) = (1 + q) * s at balance
  have hs : 0 < s := Finset.prod_pos fun p _ => by positivity
  have hlt : s < 2 * m := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    nlinarith
  refine ⟨Nat.not_dvd_ordCompl hp hn0, hlt, ?_⟩
  rw [Nat.mul_sub]
  have he : q * (2 * m) = s + q * s := by nlinarith
  omega
