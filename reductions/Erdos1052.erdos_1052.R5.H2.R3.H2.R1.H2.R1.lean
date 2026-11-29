import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1_H2_R1

-- Bound repeated prime divisors of an individual shifted prime power.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, ∀ q : ℕ, q.Prime → Even (n.factorization q) →
      q ^ 2 ∣ 1 + p ^ n.factorization p → q ≤ 2 * padicValNat 2 n

-- Bound prime divisors shared by two distinct shifted prime powers.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
      ∀ q : ℕ, q.Prime → Even (n.factorization q) →
        q ∣ Nat.gcd (1 + p ^ n.factorization p) (1 + r ^ n.factorization r) →
        q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hab _ _ q hq _ _ he hev _
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hs : q ^ 2 ∣ ∏ p ∈ n.primeFactors, f p := by
    change q ^ 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)
    rw [OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right ((hq.pow_dvd_iff_le_factorization hn.2.ne').2 he) 2
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff f).1
    ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hs)
  obtain ⟨k, hk⟩ := hqp
  rw [← Finset.mul_prod_erase _ _ hp, hk, pow_two, mul_assoc] at hs
  have hrest := Nat.dvd_of_mul_dvd_mul_left hq.pos hs
  rcases hq.dvd_mul.mp hrest with h | h
  · apply hA n hn (by omega) p hp q hq hev
    change q ^ 2 ∣ f p
    rw [hk, pow_two]
    exact Nat.mul_dvd_mul_left q h
  · obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff f).1 h
    obtain ⟨hrp, hr⟩ := Finset.mem_erase.mp hr
    exact hB n hn (by omega) p hp r hr hrp.symm q hq hev
      (Nat.dvd_gcd ⟨k, hk⟩ hqr)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1_H2_R1
