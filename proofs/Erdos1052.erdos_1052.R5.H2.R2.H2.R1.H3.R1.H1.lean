import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H3_R1

/-! Removing one full prime power from the unitary-perfect product formula. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H3_R1.H1 := by
  intro n q hn hq hd htwo
  let Q := q ^ n.factorization q
  let m := n / Q
  let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  have hm : Q * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hf : m.factorization = n.factorization.erase q := Nat.factorization_ordCompl n q
  have hpfs : m.primeFactors = n.primeFactors.erase q := by
    rw [← Nat.support_factorization, hf, Finsupp.support_erase, Nat.support_factorization]
  have hexp (p : ℕ) (hp : p ≠ q) : m.factorization p = n.factorization p := by
    rw [hf, Finsupp.erase_ne hp]
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, hn.2.ne'⟩
  have hs : s = ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) := by
    unfold s
    rw [hpfs]
    exact Finset.prod_congr rfl fun p hp => by rw [hexp p (Finset.mem_erase.mp hp).1]
  have hbalance : (1 + Q) * s = 2 * n := by
    rw [hs]
    exact (Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) hqmem).trans
      (OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn)
  have hspos : 0 < s := Finset.prod_pos fun p _ => by positivity
  have hb : s + s * Q = (2 * m) * Q := by nlinarith only [hbalance, hm]
  have hlt : s < 2 * m := by
    by_contra! h
    have := Nat.mul_le_mul_right Q h
    omega
  refine ⟨?_, ?_, Nat.not_dvd_ordCompl hq hn.2.ne', Nat.sub_pos_of_lt hlt, ?_⟩
  · exact (m.factorization_def Nat.prime_two).symm.trans
      ((hexp 2 htwo.symm).trans (n.factorization_def Nat.prime_two))
  · intro p hp hpq
    exact ⟨hpfs ▸ Finset.mem_erase.mpr ⟨hpq, hp⟩, hexp p hpq⟩
  · change (2 * m - s) * Q = s
    rw [Nat.sub_mul]
    omega
