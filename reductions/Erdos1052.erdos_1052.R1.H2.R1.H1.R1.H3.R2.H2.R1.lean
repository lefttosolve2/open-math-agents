import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2
-- Credit: @survexman
--
-- Let p be the least repeated odd prime of a unitary perfect n whose repeated odd support S is
-- non-admissible with at most K members, and put e = v_p(n). The proof of main derives:
--   * p ≤ 526 * K * (K + 3) (otherwise S would be admissible);
--   * 1 + p ^ e ∣ 2 * n (balance equation);
--   * every odd prime q with q ^ 2 ∣ 1 + p ^ e lies in S, so 1 + p ^ e is squarefree away from 2
--     and the other (at most K - 1) members of S.
-- It then splits on the parity of e. For odd e also p + 1 ∣ 2 * n. For even e the number
-- 1 + p ^ e is 2 mod 4 and all its odd prime divisors are 1 mod 4.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Odd exponent branch.
def H1 : Prop :=
  ∀ K p : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) →
    p ≤ 526 * K * (K + 3) →
    1 + p ^ n.factorization p ∣ 2 * n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ 1 + p ^ n.factorization p → q ∈ S) →
    Odd (n.factorization p) → p + 1 ∣ 2 * n →
    n.factorization p ≤ A

-- Even exponent branch.
def H2 : Prop :=
  ∀ K p : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) →
    p ≤ 526 * K * (K + 3) →
    1 + p ^ n.factorization p ∣ 2 * n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ 1 + p ^ n.factorization p → q ∈ S) →
    Even (n.factorization p) → (1 + p ^ n.factorization p) % 4 = 2 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + p ^ n.factorization p → q % 4 = 1) →
    n.factorization p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H2 := by
  intro h1 h2 K p hp
  obtain ⟨A1, hA1⟩ := h1 K p hp
  obtain ⟨A2, hA2⟩ := h2 K p hp
  refine ⟨max A1 A2, fun n hn S hS hk hbad hK hpS hmin => ?_⟩
  have hloc : p ≤ 526 * K * (K + 3) := by
    by_contra hlt
    rw [not_le] at hlt
    apply hbad
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.admissible_of_large_members S hk
    intro z hz
    have h1 := hmin z hz
    have h2 : 526 * S.card * (S.card + 3) ≤ 526 * K * (K + 3) := by gcongr
    omega
  obtain ⟨-, hp2, hpsq⟩ := (hS p).1 hpS
  have hpn : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, dvd_trans (dvd_pow_self p two_ne_zero) hpsq, hn.2.ne'⟩
  have hdvd : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpn
  have hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ 1 + p ^ n.factorization p → q ∈ S := by
    intro q hq hq2 h
    have h3 : q ^ 2 ∣ 2 * n := h.trans hdvd
    have hc : Nat.Coprime (q ^ 2) 2 :=
      Nat.Coprime.pow_left 2 ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
    exact (hS q).2 ⟨hq, hq2, hc.dvd_of_dvd_mul_left h3⟩
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  rcases Nat.even_or_odd (n.factorization p) with he | ho
  · refine le_trans (hA2 n hn S hS hk hbad hK hpS hmin hloc hdvd hsq he ?_ ?_) (le_max_right _ _)
    · obtain ⟨m, hm⟩ := he
      have hodd : Odd (p ^ m) := hpodd.pow
      obtain ⟨k, hk'⟩ := hodd
      have hmod : (p ^ m) ^ 2 = 4 * (k * k + k) + 1 := by rw [hk']; ring
      rw [hm, ← two_mul, pow_mul', hmod]
      omega
    · intro q hq hq2 hq3
      obtain ⟨m, hm⟩ := he
      have : Fact q.Prime := ⟨hq⟩
      have hz : ((1 + p ^ n.factorization p : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 hq3
      have hy : ((p : ZMod q) ^ m) ^ 2 = -1 := by
        rw [hm, ← two_mul, pow_mul'] at hz
        push_cast at hz
        linear_combination hz
      have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hy
      have h4 := (hq.odd_of_ne_two hq2)
      rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 h4) with h | h
      · exact h
      · exact absurd h h3
  · refine le_trans (hA1 n hn S hS hk hbad hK hpS hmin hloc hdvd hsq ho ?_) (le_max_left _ _)
    have h := Odd.nat_add_dvd_pow_add_pow p 1 ho
    rw [one_pow, add_comm (p ^ n.factorization p) 1] at h
    exact h.trans hdvd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
