import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H1_R1_H4_R1

-- Force the 3-chain and use abundance to exclude the two small Mersenne roots.
def H1 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), m % 4 = 2 → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    7 ∈ S → 13 ∈ S → 103 ∈ S →
    (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p) →
    ({3, 5, 7, 13, 103} : Finset ℕ) ⊆ S ∧ 31 ∉ S ∧ 127 ∉ S

-- Color the remaining primes by the chain from 103 or by a large Mersenne root.
def H2 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), m % 4 = 2 → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    ({3, 5, 7, 13, 103} : Finset ℕ) ⊆ S → 31 ∉ S → 127 ∉ S →
    (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p) →
    let T := S \ ({3, 5, 7, 13, 103} : Finset ℕ)
    ∃ c : ℕ → ℕ,
      (∀ p ∈ T, c p = 0 → 823 ≤ p) ∧
      (∀ p ∈ T, ∀ i, c p = i + 1 → 2 ^ (13 + 2 * i) ≤ p + 1) ∧
      (∀ p ∈ T, ∀ q ∈ T, c p = c q → p < q → 2 * p ≤ q + 1)

-- A finite geometric-chain estimate, independent of the prime balance equation.
def H3 : Prop :=
  ∀ S : Finset ℕ,
    (let T := S \ ({3, 5, 7, 13, 103} : Finset ℕ)
    ∃ c : ℕ → ℕ,
      (∀ p ∈ T, c p = 0 → 823 ≤ p) ∧
      (∀ p ∈ T, ∀ i, c p = i + 1 → 2 ^ (13 + 2 * i) ≤ p + 1) ∧
      (∀ p ∈ T, ∀ q ∈ T, c p = c q → p < q → 2 * p ≤ q + 1)) →
    1000 * (∏ p ∈ S, (p + 1)) ≤ 1994 * (∏ p ∈ S, p)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H1_R1.H4 := by
  intro force cover bound m S hm hr hp h7 h13 h103 he
  obtain ⟨hs, ha, hb⟩ := force m S hr hp h7 h13 h103 he
  have h := bound S (cover m S hr hp hs ha hb he)
  have hpow : 1024 ≤ (2 : ℕ) ^ m := by
    calc
      1024 = (2 : ℕ) ^ 10 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hmem => (hp p hmem).1.pos
  have hh := Nat.mul_le_mul_left (2 ^ m + 1) h
  rw [pow_succ] at he
  have strict := Nat.mul_lt_mul_of_pos_right
    (show (2 ^ m + 1) * 1994 < 1000 * (2 ^ m * 2) by omega) hpos
  nlinarith only [hh, strict, congrArg (fun t : ℕ => 1000 * t) he]

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H1_R1_H4_R1
