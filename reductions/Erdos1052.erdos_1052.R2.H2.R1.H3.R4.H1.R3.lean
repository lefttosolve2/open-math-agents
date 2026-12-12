import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R3

open scoped BigOperators

def H1 : Prop :=
  ∀ n c b P : ℕ, 0 < c → Nat.Coprime n b → n ∣ b * c * P →
    n / Nat.gcd n c ∣ P

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    ∀ d ∈ c.divisors, 1 < d →
    {a : ℕ | 5 ≤ a ∧ Nat.gcd (2 ^ a + 1) c = d ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) ∧
        (2 ^ a + 1) / d ∣ ∏ p ∈ S, p ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4.H1 := by
  intro cancel fibers c hc hp hk σ hσ
  classical
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hk
  let D := c.divisors.filter (1 < ·)
  apply (D.finite_toSet.biUnion (fun d hd =>
    fibers c hc hp hk hσ d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)).subset
  intro a ha
  obtain ⟨ha5, ⟨q, hq, hqn⟩, S, hs, hpr, hf, hv, hb⟩ := ha
  let d := Nat.gcd (2 ^ a + 1) c
  have hqd : q ∣ d := Nat.dvd_gcd hqn (Nat.dvd_of_mem_primeFactors hq)
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hc0)
  have hd : d ∈ D := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hc0⟩,
      lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hq).one_lt (Nat.le_of_dvd hdpos hqd)⟩
  refine Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd, ha5, rfl, S, hs, hpr, hf, ?_, hv, hb⟩⟩
  apply cancel _ _ (2 ^ (a + 1)) _ (Nat.pos_of_ne_zero hc0)
  · apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have h := dvd_pow_self 2 (show a ≠ 0 by omega)
    intro hdiv
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hdiv)
  · rw [← hb]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R3
