import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2.H2 := by
  intro n _hn
  dsimp only
  intro _ha1 heq
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let PR : ℚ := ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)
  let PS : ℚ := ∏ p ∈ S, (1 + (p : ℚ)⁻¹)
  have h2gt1 : (1 : ℚ) < 1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by
    have : (0 : ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
    linarith
  have hPR_ge1 : 1 ≤ PR :=
    Finset.one_le_prod fun q _ => by
      have : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
      linarith
  have hPS_pos : 0 < PS :=
    Finset.prod_pos fun p hp => by
      have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
      linarith
  have hPRPS_pos : 0 < PR * PS := mul_pos (by linarith) hPS_pos
  have hlt1 : PR * PS < 2 := by
    have heq' : (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (PR * PS) = 2 := by
      simpa [PR, PS, R, S, mul_assoc] using heq
    nlinarith
  have hlt2 : PS < 2 := by nlinarith
  refine ⟨hlt1, hlt2, ?_⟩
  have hden_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hmul_eq : (∏ p ∈ S, (p : ℚ)) * PS = ∏ p ∈ S, ((1 : ℚ) + (p : ℚ)) := by
    dsimp only [PS]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
    field_simp [hp0]
    ring
  have hltQ : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    nlinarith
  exact_mod_cast hltQ
