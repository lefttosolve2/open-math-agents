import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H2_R2_H2_R1

/-- Bound the shifted simple primes inherited from the linear factor. -/
def H1 : Prop :=
  ∃ a : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, Odd (n.factorization q) →
    ∀ p ∈ (1 + q).primeFactors, n.factorization p = 1 → ¬ 2 ^ a ∣ 1 + p

/-- Bound the shifted simple primes introduced by the complementary factor
of an odd power with exponent greater than one. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q ∈ n.primeFactors, Odd (n.factorization q) → 1 < n.factorization q →
    ∀ p : ℕ, p.Prime → ¬ p ∣ 1 + q →
      p ∣ (1 + q ^ n.factorization q) / (1 + q) →
      n.factorization p = 1 → ¬ 2 ^ b ∣ 1 + p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H2_R2.H2 := by
  intro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨max a b, ?_⟩
  intro n hn hs q hq ho p hp he hd
  obtain ⟨hpp, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
  by_cases hl : p ∣ 1 + q
  · exact ha n hn hs q hq ho p (Nat.mem_primeFactors.mpr ⟨hpp, hl, by positivity⟩) he
      ((pow_dvd_pow 2 (le_max_left a b)).trans hd)
  have hlarge : 1 < n.factorization q := by
    by_contra! h
    have hone : n.factorization q = 1 := by obtain ⟨k, hk⟩ := ho; omega
    exact hl (by simpa [hone] using hdiv)
  have hfactor : 1 + q ∣ 1 + q ^ n.factorization q := by
    simpa using ho.nat_add_dvd_pow_add_pow (x := 1) (y := q)
  have hprod := Nat.div_mul_cancel hfactor
  rw [← hprod] at hdiv
  exact hb n hn hs q hq ho hlarge p hpp hl ((hpp.dvd_mul.mp hdiv).resolve_right hl) he
    ((pow_dvd_pow 2 (le_max_right a b)).trans hd)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H2_R2_H2_R1
