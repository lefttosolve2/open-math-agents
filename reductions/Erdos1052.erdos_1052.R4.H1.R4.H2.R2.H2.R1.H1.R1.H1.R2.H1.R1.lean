import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H1_R2_H1_R1

/-- A bounded cyclotomic index at which the binary base and the
negative seed have a common root-of-unity certificate. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ b : ℕ, (∀ i < 2, 1 + 2 ^ i * b ∈ S ∧ (1 + 2 ^ i * b) % 3 ≠ 2) →
      ∃ d ≤ D, ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ 2 ^ d - 1 ∧
        0 < d ∧ orderOf (2 : ZMod q) = d ∧ (-(b : ZMod q)) ^ d = 1

/-- In a prime field the powers of an element of order d exhaust
the d-th roots of unity. Apply this to the inverse negative seed. -/
def H2 : Prop :=
  ∀ q b d : ℕ, q.Prime → q ≠ 2 → 0 < d → orderOf (2 : ZMod q) = d →
    (-(b : ZMod q)) ^ d = 1 → ∃ j : ℕ, q ∣ 1 + 2 ^ j * b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨D, bound⟩ orbit
  refine ⟨2 ^ D, ?_⟩
  intro n S hn hp hs hm b pair
  obtain ⟨d, hd, q, prime, odd, divides, pos, ord, root⟩ :=
    bound n hn hp hs hm b pair
  have large : 1 < (2 : ℕ) ^ d := Nat.one_lt_pow pos.ne' (by decide)
  have le := Nat.le_of_dvd (show 0 < 2 ^ d - 1 by omega) divides
  have mono : (2 : ℕ) ^ d ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hd
  exact ⟨q, prime, odd, by omega, orbit q b d prime odd pos ord root⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H1_R2_H1_R1
