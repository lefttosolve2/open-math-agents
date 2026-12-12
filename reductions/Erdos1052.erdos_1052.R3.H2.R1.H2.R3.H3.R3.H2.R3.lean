import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2.R3 of step Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R3

-- Fixed-factor-count finiteness (Subbarao and Warren, Theorem 4)
-- gives a bound for the exponent on each individual class.
def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k → ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card = k → padicValNat 2 n ≤ b

-- The remaining open assertion bounds the number of distinct primes.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3.H2 := by
  intro hf hc
  obtain ⟨K, hK⟩ := hc
  have bounds (k : ℕ) : ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      10 ≤ k → n.primeFactors.card = k → padicValNat 2 n ≤ b := by
    by_cases hk : 10 ≤ k
    · obtain ⟨b, hb⟩ := hf k hk
      exact ⟨b, fun n hn _ he => hb n hn he⟩
    · exact ⟨0, fun _ _ h => (hk h).elim⟩
  choose b hb using bounds
  refine ⟨(Finset.range (K + 1)).sup b, fun n hn hk => ?_⟩
  apply (hb n.primeFactors.card n hn hk rfl).trans
  exact Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hK n hn hk)))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R3
