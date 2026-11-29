import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R1
-- Credit: @diesimones
-- H2 := ∀ c : ℕ, 1 ≤ c → ∃ L₀ : ℕ, ∀ N ≥ L₀,     54 * c * ((range N).filter Nat.Prime).card ≤ N

lemma oma_prime_density (A : ℕ) : ∃ X₀ : ℕ, ∀ X ≥ X₀, A * (Nat.primesBelow X).card ≤ X := by
  have h1 := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 4 * (A : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ x := Filter.eventually_ge_atTop 1
  have h4 := tendsto_natCast_atTop_atTop.eventually (h1.and (h2.and h3))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp h4
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hpi, hlog, hx1⟩ := hX₀ X hX
  rw [Nat.floor_natCast] at hpi
  have hcard : (Nat.primesBelow X).card ≤ Nat.primeCounting X := by
    rw [Nat.primesBelow_card_eq_primeCounting']
    exact Nat.monotone_primeCounting' (Nat.le_succ X)
  rcases Nat.eq_zero_or_pos A with hA | hA
  · simp [hA]
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  have hlogpos : 0 < Real.log X := by linarith
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have key : (A : ℝ) * (Nat.primeCounting X) ≤ X := by
    have hp : (Nat.primeCounting X : ℝ) ≤ 4 * X / Real.log X := by
      calc (Nat.primeCounting X : ℝ) ≤ (Real.log 4 + 1) * X / Real.log X := hpi
        _ ≤ 4 * X / Real.log X := by
          apply div_le_div_of_nonneg_right _ hlogpos.le
          nlinarith
    calc (A : ℝ) * Nat.primeCounting X ≤ A * (4 * X / Real.log X) :=
          mul_le_mul_of_nonneg_left hp hApos.le
      _ = (4 * A) * X / Real.log X := by ring
      _ ≤ Real.log X * X / Real.log X := by
          apply div_le_div_of_nonneg_right _ hlogpos.le
          nlinarith
      _ = X := by field_simp
  have hk : A * Nat.primeCounting X ≤ X := by exact_mod_cast key
  calc A * (Nat.primesBelow X).card ≤ A * Nat.primeCounting X := Nat.mul_le_mul_left _ hcard
    _ ≤ X := hk

lemma oma_filter_card_le (X : ℕ) :
    ((Finset.range X).filter Nat.Prime).card ≤ (Nat.primesBelow X).card := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  simp [Nat.primesBelow, hp.1, hp.2]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H2 := by
  intro c _
  obtain ⟨X₀, hX₀⟩ := oma_prime_density (54 * c)
  refine ⟨X₀, fun X hX => le_trans (Nat.mul_le_mul_left _ (oma_filter_card_le X)) (hX₀ X hX)⟩

