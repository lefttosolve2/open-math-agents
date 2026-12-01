import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1

/-! The cofactor after removing 5 from the even-exponent Fermat factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → n.factorization 23 % 256 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    64 ≤ padicValNat 2 n →
    ∀ p ∈ ((2 ^ padicValNat 2 n + 1) / 5).primeFactors, 14936 < p

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → n.factorization 23 % 256 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    14936 < ((2 ^ padicValNat 2 n + 1) / 5).minFac → padicValNat 2 n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1.H1 := by
  intro hrough hb
  obtain ⟨B, hB⟩ := hb
  refine ⟨max 63 B, ?_⟩
  intro n hn hz he h20 h28 h4 hcore
  by_cases ha : 64 ≤ padicValNat 2 n
  · let F := (2 ^ padicValNat 2 n + 1) / 5
    have hpow : 2 ^ 64 ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have hF : 2 ≤ F := by
      have h10 : 10 ≤ 2 ^ padicValNat 2 n := (by decide : 10 ≤ 2^64).trans hpow
      dsimp [F]
      omega
    have hp : F.minFac ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd F, by omega⟩
    exact (hB n hn hz he h20 h28 h4 hcore (hrough n hn hz he h20 h28 h4 hcore ha F.minFac hp)).trans (le_max_right _ _)
  · exact (show padicValNat 2 n ≤ 63 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R2
