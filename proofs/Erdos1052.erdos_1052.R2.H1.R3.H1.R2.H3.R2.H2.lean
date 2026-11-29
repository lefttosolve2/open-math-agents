import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2
import Mathlib.Tactic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2.H2 := by
  intro n hn
  dsimp only
  intro ha3 hEq
  let a : ℕ := n.factorization 2
  let S : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let A : ℚ := 1 + ((2 : ℚ) ^ a)⁻¹
  let B : ℚ := ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)
  let C : ℚ := ∏ p ∈ S, (1 + (p : ℚ)⁻¹)
  have hA : 1 < A := by
    have hpow : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have hinv : (0 : ℚ) < ((2 : ℚ) ^ a)⁻¹ := inv_pos.mpr hpow
    dsimp [A]
    linarith
  have hABC : A * (B * C) = 2 := by
    simpa [A, B, C, a, mul_assoc] using hEq
  have hBC_lt : B * C < 2 := by
    nlinarith [hA, hABC]
  have hB_ge : (1 : ℚ) ≤ B := by
    dsimp [B]
    apply Finset.one_le_prod
    intro q hq
    have hpow : (0 : ℚ) ≤ (q : ℚ) ^ n.factorization q := by positivity
    have hinv : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := inv_nonneg.mpr hpow
    linarith
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    apply Finset.prod_nonneg
    intro p hp
    have hppos : (0 : ℚ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    positivity
  have hC_le : C ≤ B * C := by
    have := mul_le_mul_of_nonneg_right hB_ge hC_nonneg
    simpa using this
  have hC_lt : C < 2 := lt_of_le_of_lt hC_le hBC_lt
  refine ⟨hBC_lt, hC_lt, ?_⟩
  have hP_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hprod_id : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) = (∏ p ∈ S, (p : ℚ)) * C := by
    rw [Nat.cast_prod]
    dsimp [C]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpne : (p : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
    push_cast
    field_simp [hpne]
    ring
  have hrat : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < 2 * (∏ p ∈ S, (p : ℚ)) := by
    rw [hprod_id]
    have := mul_lt_mul_of_pos_left hC_lt hP_pos
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hcast : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
    simpa [Nat.cast_prod] using hrat
  change (∏ p ∈ S, (1 + p) : ℕ) < 2 * (∏ p ∈ S, p)
  exact_mod_cast hcast
