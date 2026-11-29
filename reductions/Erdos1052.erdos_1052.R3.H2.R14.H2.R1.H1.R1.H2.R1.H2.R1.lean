import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H2_R1_H2_R1

-- Exclude one residue class among primes occurring to odd multiplicity.
def H1 : Prop :=
  ∃ t : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 → P ∣ 2 ^ padicValNat 2 n + 1 →
    r.Prime → 3 ≤ r → r < P → r ^ 2 ∣ n →
    ∀ q ∈ n.primeFactors, Odd (n.factorization q) → ¬ 2 ^ (t + 2) ∣ q + 1

-- Above modulus four, a power congruent to minus one has odd exponent
-- and its base is already congruent to minus one at the same modulus.
def H2 : Prop :=
  ∀ q e t : ℕ, 2 ^ (t + 2) ∣ 1 + q ^ e →
    Odd e ∧ 2 ^ (t + 2) ∣ q + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨t, hex⟩ hpow
  refine ⟨t + 1, ?_⟩
  intro n P r hn hP h5 hm he hd hr h3 hlt hs q hq
  by_contra! h
  have hv : t + 2 ≤ padicValNat 2 (1 + q ^ n.factorization q) := by omega
  have hdiv := dvd_trans (pow_dvd_pow 2 hv) (pow_padicValNat_dvd (p := 2) (n := 1 + q ^ n.factorization q))
  obtain ⟨ho, hb⟩ := hpow q _ t hdiv
  exact hex n P r hn hP h5 hm he hd hr h3 hlt hs q hq ho hb

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H2_R1_H2_R1
