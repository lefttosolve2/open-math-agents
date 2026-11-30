import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R3.H2.R1.H2: the primes have density zero.
-- The same statement is H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R1.H2.R1, proved upstream by Shiva Pochampally
-- (proofs/Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R1.H2.R1.H2.lean); this proof follows the same route.

open Filter in
/-- Chebyshev upper bound: `π x ≤ (log 4 + 1) x / log x` for all large `x`, and `log x → ∞`,
so `A · #{p < X prime} ≤ X` for all large `X`. -/
theorem prime_density_zero (A : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, A * ((Finset.range X).filter Nat.Prime).card ≤ X := by
  have hev : ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x ∧
        (A : ℝ) * (Real.log 4 + 1) ≤ Real.log x ∧ (3 : ℝ) ≤ x :=
    (Chebyshev.eventually_primeCounting_le one_pos).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop _).and (eventually_ge_atTop 3))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  refine ⟨⌈x₀⌉₊, fun X hX => ?_⟩
  obtain ⟨hpi, hlog, h3⟩ := hx₀ (X : ℝ) ((Nat.le_ceil x₀).trans (by exact_mod_cast hX))
  rw [Nat.floor_natCast] at hpi
  have hcard : ((Finset.range X).filter Nat.Prime).card ≤ Nat.primeCounting X := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_monotone _ (Nat.le_succ X)
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have key : (A : ℝ) * Nat.primeCounting X ≤ X := by
    calc (A : ℝ) * Nat.primeCounting X ≤ A * ((Real.log 4 + 1) * X / Real.log X) :=
          mul_le_mul_of_nonneg_left hpi hA
      _ = (A * (Real.log 4 + 1)) * X / Real.log X := by ring
      _ ≤ Real.log X * X / Real.log X :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog (by linarith)) hL.le
      _ = X := by field_simp
  have hc : ((A * ((Finset.range X).filter Nat.Prime).card : ℕ) : ℝ) ≤ X := by
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hA) key
  exact_mod_cast hc

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1.H2 :=
  fun A _ => prime_density_zero A
