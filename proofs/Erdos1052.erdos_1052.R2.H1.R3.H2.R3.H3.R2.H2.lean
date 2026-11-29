import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2.H2 := by
  classical
  intro n hn
  dsimp only
  intro h3 hrat
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hrat' : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      ((∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
       (∏ p ∈ S, (1 + (p : ℚ)⁻¹))) = 2 := by
    simpa [S, R, mul_assoc] using hrat
  have hu1 : (1 : ℚ) < 1 + ((2 : ℚ) ^ n.factorization 2)⁻¹ := by
    have hpos : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
    linarith
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_filter.mp (show p ∈ n.primeFactors.filter
        (fun p => p ≠ 2 ∧ n.factorization p = 1) from hp)).1
  have hQpos : (0 : ℚ) < ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (0 : ℚ) < p := by exact_mod_cast (hSprime p hp).pos
    have hp3 : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.mpr hp2
    linarith
  have hP1 : (1 : ℚ) ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) := by
    refine Finset.one_le_prod fun q _ => ?_
    have hnn : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
    linarith
  have hXlt : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by
    nlinarith [hrat', hu1]
  have hQlt : (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by
    nlinarith [hXlt, hP1, hQpos]
  have hApos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := by
    refine Finset.prod_pos fun p hp => ?_
    exact_mod_cast (hSprime p hp).pos
  have hkey : (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) = (∏ p ∈ S, (p : ℚ)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp2 : p.Prime := hSprime p hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp2.ne_zero
    push_cast
    field_simp
    ring
  have hnat : (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) < 2 * (∏ p ∈ S, (p : ℚ)) := by
    rw [hkey]
    nlinarith [hQlt, hApos]
  have hfinal : ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p := by
    have hq : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
      rw [Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod]
      exact hnat
    exact_mod_cast hq
  exact ⟨hXlt, hQlt, hfinal⟩
