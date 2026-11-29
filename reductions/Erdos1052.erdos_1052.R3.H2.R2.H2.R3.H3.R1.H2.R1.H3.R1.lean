import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R1_H3_R1

-- Bound the dyadic valuation of the exponent of 2 in n.
def H1 : Prop :=
  ∃ S : ℕ, ∀ n s t : ℕ, Erdos1052.IsUnitaryPerfect n →
    Odd t → n.factorization 2 = 2 ^ s * t → s ≤ S

-- For each relevant prime, compress the odd multiplier while retaining divisibility.
def H2 : Prop :=
  ∃ T : ℕ, ∀ n q s t : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime →
    q ∣ n → Odd t → n.factorization 2 = 2 ^ s * t →
    q ∣ 2 ^ (2 ^ s * t) + 1 →
    ∃ u : ℕ, Odd u ∧ u ≤ T ∧ q ∣ 2 ^ (2 ^ s * u) + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R1.H3 := by
  rintro ⟨S, hS⟩ ⟨T, hT⟩
  refine ⟨max 2 (2 ^ (2 ^ S * T) + 1), ?_⟩
  intro n q hn hq hqn hd
  by_cases hz : n.factorization 2 = 0
  · simp only [hz, pow_zero, Nat.reduceAdd] at hd
    exact (Nat.le_of_dvd (by decide) hd).trans (le_max_left _ _)
  obtain ⟨s, t, ht, he⟩ := Nat.exists_eq_two_pow_mul_odd hz
  rw [he] at hd
  obtain ⟨u, _, hu, hdu⟩ := hT n q s t hn hq hqn ht he hd
  have hs := hS n s t hn ht he
  have hmul := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hs) hu
  exact (Nat.le_of_dvd (Nat.succ_pos _) hdu).trans
    ((Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) hmul) 1).trans
      (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1_H2_R1_H3_R1
