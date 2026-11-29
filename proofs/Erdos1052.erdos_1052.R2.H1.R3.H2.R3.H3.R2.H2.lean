import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2.H2 := by
  intro n hn
  dsimp only
  intro _ha3 hrat
  let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  let X : ℚ := ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)
  let Y : ℚ := ∏ p ∈ P, (1 + (p : ℚ)⁻¹)
  have hX1 : 1 ≤ X := Finset.one_le_prod fun q _ => by
    linarith [show (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ by positivity]
  have hY1 : 1 ≤ Y := Finset.one_le_prod fun p _ => by
    linarith [show (0 : ℚ) ≤ (p : ℚ)⁻¹ by positivity]
  have h2pos : 0 < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  have hrat' : (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (X * Y) = 2 := by
    simpa only [X, Y, mul_assoc] using hrat
  have hXY_lt2 : X * Y < 2 := by nlinarith
  have hY_lt2 : Y < 2 := by nlinarith
  have hP_pos : ∀ p ∈ P, (0 : ℚ) < p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hprodP_pos : 0 < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos hP_pos
  have hmul_eq : Y * (∏ p ∈ P, (p : ℚ)) = ∏ p ∈ P, (1 + (p : ℚ)) := by
    dsimp only [Y]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := (hP_pos p hp).ne'
    rw [add_mul, one_mul, inv_mul_cancel₀ hp0, add_comm]
  have hlt_q : (∏ p ∈ P, (1 + (p : ℚ))) < 2 * (∏ p ∈ P, (p : ℚ)) := by
    have h := mul_lt_mul_of_pos_right hY_lt2 hprodP_pos
    rwa [hmul_eq] at h
  have hcast : ((∏ p ∈ P, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ P, p : ℕ) : ℚ) := by
    push_cast
    exact hlt_q
  exact ⟨hXY_lt2, hY_lt2, Nat.cast_lt.mp hcast⟩
