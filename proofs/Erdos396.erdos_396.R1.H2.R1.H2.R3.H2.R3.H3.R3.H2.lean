import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3
import Mathlib.NumberTheory.Chebyshev

open Filter Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3.H2 := by
  intro m _
  have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hcountReal : ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x :=
    Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one
  have hcount : ∀ᶠ X : ℕ in atTop,
      (Nat.primeCounting X : ℝ) ≤ (Real.log 4 + 1) * X / Real.log X := by
    simpa only [Nat.floor_natCast] using
      hcast.eventually hcountReal
  have hlog : ∀ᶠ X : ℕ in atTop, (m : ℝ) * (Real.log 4 + 1) ≤ Real.log X :=
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop _
  apply Filter.eventually_atTop.mp
  filter_upwards [hcount, hlog, eventually_ge_atTop (2 : ℕ)] with X hX hXL h2
  have hcard : ((range X).filter Nat.Prime).card ≤ Nat.primeCounting X := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (filter_subset_filter _ (range_mono (Nat.le_succ _)))
  have hpositive : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have he : (m : ℝ) * (((range X).filter Nat.Prime).card : ℝ) ≤ (X : ℝ) := by
    calc
      _ ≤ (m : ℝ) * Nat.primeCounting X := by gcongr
      _ ≤ (m : ℝ) * ((Real.log 4 + 1) * X / Real.log X) := by gcongr
      _ = ((X : ℝ) * ((m : ℝ) * (Real.log 4 + 1))) / Real.log X := by ring
      _ ≤ X := (div_le_iff₀ hpositive).mpr (mul_le_mul_of_nonneg_left hXL (by positivity))
  exact_mod_cast he
