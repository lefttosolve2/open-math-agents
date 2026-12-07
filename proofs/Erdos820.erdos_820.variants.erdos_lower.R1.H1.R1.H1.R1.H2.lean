import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction
-- Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1
-- Credit: @rickyars

/-!
# Chebyshev's lower bound `θ(y) ≥ y / 2` for large `y`

We go through `ψ` (von Mangoldt) rather than `θ` directly: `ψ(n) ≥ n log 2 - log(n+1)`
(`Chebyshev.psi_ge`), and `ψ - θ ≤ C √x` for some absolute constant `C`
(`Chebyshev.psi_sub_theta_le_mul_sqrt`). Absorbing both error terms `log(y+1)` and `C √y`
into `(log 2) y / 2` via elementary `log t ≤ δ t - 1 - log δ` / AM-GM bounds gives the result
for large `y`.
-/

namespace Erdos820ChebyshevStep

open Filter Finset Real

/-- `log t ≤ δ t - 1 - log δ` for `t, δ > 0` (apply `Real.log_le_sub_one_of_pos` to `δ * t`). -/
theorem log_absorb (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : 0 < t) :
    Real.log t ≤ δ * t - 1 - Real.log δ := by
  have h1 : Real.log (δ * t) ≤ δ * t - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_mul hδ.ne' ht.ne'] at h1
  linarith

/-- AM-GM: `√y ≤ (ε y + 1/ε) / 2` for `ε > 0`, `y ≥ 0`. -/
theorem sqrt_absorb (ε : ℝ) (hε : 0 < ε) (y : ℝ) (hy : 0 ≤ y) :
    Real.sqrt y ≤ (ε * y + 1 / ε) / 2 := by
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy
  have key : 2 * ε * Real.sqrt y ≤ ε ^ 2 * y + 1 := by
    nlinarith [sq_nonneg (ε * Real.sqrt y - 1), Real.sqrt_nonneg y]
  have heq : (ε * y + 1 / ε) / 2 = (ε ^ 2 * y + 1) / (2 * ε) := by field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith

theorem main :
    ∀ᶠ y : ℕ in atTop, (y : ℝ) ≤ 2 * ∑ p ∈ Nat.primesLE y, Real.log p := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set C' : ℝ := max C 0 with hC'def
  have hC'nonneg : 0 ≤ C' := le_max_right _ _
  have hC' : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ C' * x.sqrt := by
    intro x
    rcases le_total C 0 with h | h
    · have : C * x.sqrt ≤ C' * x.sqrt :=
        mul_le_mul_of_nonneg_right (h.trans hC'nonneg) (Real.sqrt_nonneg x)
      linarith [hC x]
    · have hCC' : C ≤ C' := le_max_left _ _
      have : C * x.sqrt ≤ C' * x.sqrt :=
        mul_le_mul_of_nonneg_right hCC' (Real.sqrt_nonneg x)
      linarith [hC x]
  have l2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  set a : ℝ := 2 * Real.log 2 - 1 with ha_def
  have ha_pos : 0 < a := by rw [ha_def]; linarith
  set δ : ℝ := a / 8 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
  set ε : ℝ := a / (4 * (C' + 1)) with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  -- 2 log(y+1) ≤ (a/4) y + K1 exactly, with K1 = a/4 - 2 - 2 log δ (no slack: 2δ = a/4)
  set K1 : ℝ := a / 4 - 2 - 2 * Real.log δ with hK1_def
  have hbound1 : ∀ y : ℝ, 0 < y → 2 * Real.log (y + 1) ≤ (a / 4) * y + K1 := by
    intro y hy
    have h1 : Real.log (y + 1) ≤ δ * (y + 1) - 1 - Real.log δ :=
      log_absorb δ hδ_pos (y + 1) (by linarith)
    have h2δ : 2 * δ = a / 4 := by rw [hδ_def]; ring
    rw [hK1_def]
    nlinarith [h1, h2δ]
  -- C' ε ≤ a / 4, since C' / (C' + 1) ≤ 1
  have hCeps : C' * ε ≤ a / 4 := by
    have heq : C' * ε = (C' * a) / (4 * (C' + 1)) := by rw [hε_def]; ring
    rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [ha_pos, hC'nonneg]
  -- 2 C' √y ≤ (a/4) y + K2, with K2 = C' / ε
  set K2 : ℝ := C' / ε with hK2_def
  have hbound2 : ∀ y : ℝ, 0 ≤ y → 2 * C' * Real.sqrt y ≤ (a / 4) * y + K2 := by
    intro y hy
    have h2 : Real.sqrt y ≤ (ε * y + 1 / ε) / 2 := sqrt_absorb ε hε_pos y hy
    have hmul : 2 * C' * Real.sqrt y ≤ 2 * C' * ((ε * y + 1 / ε) / 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hexpand : 2 * C' * ((ε * y + 1 / ε) / 2) = C' * ε * y + K2 := by
      rw [hK2_def]; field_simp
    rw [hexpand] at hmul
    nlinarith [hmul, hCeps, hy]
  -- combine: log(y+1) + C' √y ≤ (a/4) y + (K1 + K2)/2
  have b_pos : 0 < Real.log 2 / 2 - 1 / 4 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((K1 + K2) / 2 / (Real.log 2 / 2 - 1 / 4)))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (N : ℝ)] with y hy
  have hNy : (N : ℝ) ≤ (y : ℝ) := hy
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by
    have h1 : (1 : ℝ) ≤ max 1 ((K1 + K2) / 2 / (Real.log 2 / 2 - 1 / 4)) := le_max_left _ _
    linarith [hN]
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have h1 := hbound1 y hy0
  have h2 := hbound2 y hy0.le
  have hcomb : Real.log ((y : ℝ) + 1) + C' * Real.sqrt y ≤ (a / 4) * y + (K1 + K2) / 2 := by
    linarith
  have hψy : (y : ℝ) * Real.log 2 - Real.log (y + 1) ≤ Chebyshev.psi (y : ℝ) := by
    simpa using Chebyshev.psi_ge y
  have hpsitheta : Chebyshev.psi (y : ℝ) - Chebyshev.theta (y : ℝ) ≤ C' * Real.sqrt y := hC' y
  have hθ_ge : (y : ℝ) * Real.log 2 - ((a / 4) * y + (K1 + K2) / 2) ≤ Chebyshev.theta (y : ℝ) := by
    linarith
  have hNgoal : (K1 + K2) / 2 / (Real.log 2 / 2 - 1 / 4) ≤ (y : ℝ) := by
    have h1 : (K1 + K2) / 2 / (Real.log 2 / 2 - 1 / 4) ≤
        max 1 ((K1 + K2) / 2 / (Real.log 2 / 2 - 1 / 4)) := le_max_right _ _
    linarith [hN]
  have hyb : (K1 + K2) / 2 ≤ (Real.log 2 / 2 - 1 / 4) * y := by
    rw [div_le_iff₀ b_pos] at hNgoal
    linarith
  have ha4 : a / 4 = Real.log 2 / 2 - 1 / 4 := by rw [ha_def]; ring
  have hfinal : (y : ℝ) / 2 ≤ Chebyshev.theta (y : ℝ) := by
    rw [ha4] at hθ_ge
    linarith
  have hθ_eq : Chebyshev.theta (y : ℝ) = ∑ p ∈ Nat.primesLE y, Real.log p :=
    Chebyshev.theta_eq_sum_primesLE_log y
  rw [hθ_eq] at hfinal
  linarith

end Erdos820ChebyshevStep

theorem OMA.solution :
    OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2 :=
  Erdos820ChebyshevStep.main
