import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2

-- Multiply the inequalities over the distinct prime divisors in s.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2.H1 := by
  intro m k hm s hs
  have hsub : s ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hs p hp).1, (hs p hp).2.1, hm.ne'⟩
  by_cases hm1 : m = 1
  · subst m
    simpa using Finset.card_le_card hsub |>.trans (show (1 : ℕ).primeFactors.card ≤ k by simp)
  have prod_bound : (∏ p ∈ s, p) ≤ m := Nat.le_of_dvd hm
    ((Finset.prod_dvd_prod_of_subset s m.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd m))
  apply (pow_le_pow_iff_right₀ (show 1 < m by omega)).mp
  calc
    m ^ s.card = ∏ _p ∈ s, m := by simp
    _ ≤ ∏ p ∈ s, p ^ k := Finset.prod_le_prod' (fun p hp => (hs p hp).2.2.le)
    _ = (∏ p ∈ s, p) ^ k := Finset.prod_pow ..
    _ ≤ m ^ k := Nat.pow_le_pow_left prod_bound k
