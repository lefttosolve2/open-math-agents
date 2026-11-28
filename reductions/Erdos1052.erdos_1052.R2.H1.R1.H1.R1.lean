import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1: split the repeated core by exponent 2 versus at least 3
-- Credit: @Quasar0411

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1

open scoped BigOperators

/-- Seed contribution of the odd prime powers with exponent exactly 2. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R2 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 2)
    let c2 := ∏ p ∈ R2, p ^ n.factorization p
    4 ≤ S.card → Nat.gcd c2 (2 ^ n.factorization 2 + 1) ≤ A

/-- Seed contribution of the odd prime powers with exponent at least 3. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R3 := n.primeFactors.filter (fun p => p ≠ 2 ∧ 3 ≤ n.factorization p)
    let c3 := ∏ p ∈ R3, p ^ n.factorization p
    4 ≤ S.card → Nat.gcd c3 (2 ^ n.factorization 2 + 1) ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn hS => ?_⟩
  have h2 := hA n hn
  have h3 := hB n hn
  simp only at h2 h3 hS ⊢
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hR
  have hsplit := Finset.prod_filter_mul_prod_filter_not R (fun p => n.factorization p = 2)
    (fun p => p ^ n.factorization p)
  have e1 : R.filter (fun p => n.factorization p = 2) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 2) := by
    ext p
    simp only [hR, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, h2', _⟩, h⟩; exact ⟨hp, h2', h⟩
    · rintro ⟨hp, h2', h⟩; exact ⟨⟨hp, h2', by omega⟩, h⟩
  have e2 : R.filter (fun p => ¬ n.factorization p = 2) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ 3 ≤ n.factorization p) := by
    ext p
    simp only [hR, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, h2', h1⟩, h⟩
      refine ⟨hp, h2', ?_⟩
      have hpos : 0 < n.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
          (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
      omega
    · rintro ⟨hp, h2', h⟩; exact ⟨⟨hp, h2', by omega⟩, by omega⟩
  rw [e1, e2] at hsplit
  rw [← hsplit]
  have hs : 0 < 2 ^ n.factorization 2 + 1 := by positivity
  generalize (∏ x ∈ n.primeFactors with x ≠ 2 ∧ n.factorization x = 2, x ^ n.factorization x) = c2 at *
  generalize (∏ x ∈ n.primeFactors with x ≠ 2 ∧ 3 ≤ n.factorization x, x ^ n.factorization x) = c3 at *
  generalize 2 ^ n.factorization 2 + 1 = s at *
  have hd : Nat.gcd (c2 * c3) s ∣ Nat.gcd c2 s * Nat.gcd c3 s := by
    rw [Nat.gcd_comm, Nat.gcd_comm c2, Nat.gcd_comm c3]
    exact gcd_mul_dvd_mul_gcd _ _ _
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hs)
    (Nat.gcd_pos_of_pos_right _ hs)) hd).trans (Nat.mul_le_mul (h2 hS) (h3 hS))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1
