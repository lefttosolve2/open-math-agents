import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro A _hA
  have h1 : ∀ᶠ x : ℝ in Filter.atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x :=
    Chebyshev.eventually_primeCounting_le one_pos
  have h2 : Filter.Tendsto (fun X : ℕ => (A : ℝ) * (Real.log 4 + 1) / Real.log (X : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1n : ∀ᶠ X : ℕ in Filter.atTop,
      (Nat.primeCounting ⌊(X : ℝ)⌋₊ : ℝ) ≤ (Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually h1
  have h2n : ∀ᶠ X : ℕ in Filter.atTop,
      (A : ℝ) * (Real.log 4 + 1) / Real.log (X : ℝ) < 1 :=
    h2.eventually (gt_mem_nhds one_pos)
  obtain ⟨X₀, hX₀⟩ :=
    Filter.eventually_atTop.mp (h1n.and (h2n.and (Filter.eventually_ge_atTop 2)))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hpi, hsmall, hX2⟩ := hX₀ X hX
  rw [Nat.floor_natCast] at hpi
  have hcard_le : ((Finset.range X).filter Nat.Prime).card ≤ Nat.primeCounting X := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.monotone_primeCounting' (Nat.le_succ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hmul1 : (A : ℝ) * (((Finset.range X).filter Nat.Prime).card : ℝ) ≤
      (A : ℝ) * ((Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ)) := by
    have hc : (((Finset.range X).filter Nat.Prime).card : ℝ) ≤ (Nat.primeCounting X : ℝ) := by
      exact_mod_cast hcard_le
    exact mul_le_mul_of_nonneg_left (hc.trans hpi) (Nat.cast_nonneg A)
  have hmul2 : (A : ℝ) * ((Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ)) ≤ (X : ℝ) := by
    rw [show (A : ℝ) * ((Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ)) =
      ((A : ℝ) * (Real.log 4 + 1) / Real.log (X : ℝ)) * (X : ℝ) by ring]
    nlinarith [hsmall.le]
  exact_mod_cast hmul1.trans hmul2
