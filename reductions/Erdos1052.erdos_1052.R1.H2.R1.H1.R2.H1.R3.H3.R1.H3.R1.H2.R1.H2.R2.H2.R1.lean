import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R2_H2_R1

-- Uniform relative deficiency for odd deficient integers of bounded prime support.
def H1 : Prop :=
  ∀ K : ℕ, ∃ C : ℕ, ∀ m : ℕ, Odd m → m.primeFactors.card ≤ K →
    let s := ∑ d ∈ Erdos1052.properUnitaryDivisors m, d
    s < m → m ≤ C * (m - s)

-- Bound the number of distinct primes in the sieved odd part.
def H2 : Prop :=
  ∃ K : ℕ, ∀ a t : ℕ, Odd t →
    (∑ d ∈ Erdos1052.properUnitaryDivisors ((2 ^ a + 1) * t), d) + t =
      2 ^ a * t →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ (2 ^ a + 1) * t → 128 ≤ q) →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ (2 ^ a + 1) * t ∧
      p ≤ 526 * (a + 1) * (a + 4)) →
    ((2 ^ a + 1) * t).primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R2.H2 := by
  intro hgap hrank
  obtain ⟨K, hK⟩ := hrank
  obtain ⟨C, hC⟩ := hgap K
  refine ⟨2 * C, ?_⟩
  intro a t ht he hs hp
  cases a with
  | zero => omega
  | succ b =>
    let m := (2 ^ (b + 1) + 1) * t
    let s := ∑ d ∈ Erdos1052.properUnitaryDivisors m, d
    have hodd : Odd m := by
      apply Odd.mul _ ht
      exact ⟨2 ^ b, by rw [pow_succ]; omega⟩
    have htpos : 0 < t := by obtain ⟨k, hk⟩ := ht; omega
    change s + t = 2 ^ (b + 1) * t at he
    have hm : m = s + 2 * t := by dsimp only [m]; rw [Nat.add_mul]; omega
    have h := hC m hodd (hK _ t ht he hs hp) (show s < m by omega)
    change m ≤ C * (m - s) at h
    rw [show m - s = 2 * t by omega, ← Nat.mul_assoc] at h
    have hpow := Nat.le_of_mul_le_mul_right h htpos
    have hexp := Nat.lt_two_pow_self (n := b + 1)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R2_H2_R1
