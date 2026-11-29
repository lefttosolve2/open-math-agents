import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2.H2 := by
  intro n _hn
  dsimp only
  intro _ha1 hrat
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let X : ℚ := ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)
  let Y : ℚ := ∏ p ∈ S, (1 + (p : ℚ)⁻¹)
  have hX1 : 1 ≤ X := Finset.one_le_prod fun q _ => by
    linarith [show (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ by positivity]
  have hY1 : 1 ≤ Y := Finset.one_le_prod fun p _ => by
    linarith [show (0 : ℚ) ≤ (p : ℚ)⁻¹ by positivity]
  have h2pos : 0 < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hrat' : (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (X * Y) = 2 := by
    simpa only [X, Y, mul_assoc] using hrat
  have hXY_lt2 : X * Y < 2 := by nlinarith
  have hY_lt2 : Y < 2 := by nlinarith
  have hS_pos : ∀ p ∈ S, (0 : ℚ) < p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hprodS_pos : 0 < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos hS_pos
  have hmul_eq : Y * (∏ p ∈ S, (p : ℚ)) = ∏ p ∈ S, (1 + (p : ℚ)) := by
    dsimp only [Y]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := (hS_pos p hp).ne'
    rw [add_mul, one_mul, inv_mul_cancel₀ hp0, add_comm]
  have hlt_q : (∏ p ∈ S, (1 + (p : ℚ))) < 2 * (∏ p ∈ S, (p : ℚ)) := by
    have h := mul_lt_mul_of_pos_right hY_lt2 hprodS_pos
    rwa [hmul_eq] at h
  have hcast : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
    push_cast
    exact hlt_q
  exact ⟨hXY_lt2, hY_lt2, Nat.cast_lt.mp hcast⟩
