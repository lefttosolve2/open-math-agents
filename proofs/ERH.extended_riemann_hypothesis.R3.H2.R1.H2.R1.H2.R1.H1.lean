import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Given r in (0, 1), pick k with r * (k + 2) ≤ k + 1. The hypothesis at that k bounds the
normalized Taylor coefficients times r ^ n by the constant C for n ≥ 1; the term n = 0 is added
separately.
-/

namespace ERHCauchyBridge

open Nat in
theorem bound (d : ℕ → ℂ)
    (h : ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ‖d n‖ * ((k : ℝ) + 1) ^ n ≤ (C : ℝ) * (n.factorial : ℝ) * ((k : ℝ) + 2) ^ n)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖d n / n.factorial‖ * r ^ n ≤ C := by
  have h1r : 0 < 1 - r := by linarith
  have hk : 1 / (1 - r) ≤ (⌈1 / (1 - r)⌉₊ : ℝ) := Nat.le_ceil _
  set k : ℕ := ⌈1 / (1 - r)⌉₊ with hkdef
  have hk1 : 1 ≤ (k : ℝ) * (1 - r) := by
    rw [div_le_iff₀ h1r] at hk
    exact hk
  have hkr : r * ((k : ℝ) + 2) ≤ (k : ℝ) + 1 := by nlinarith
  obtain ⟨C, hC⟩ := h k
  refine ⟨C + ‖d 0‖, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hCn := hC n hn
    have hp2 : 0 < ((k : ℝ) + 2) ^ n := by positivity
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have e1 : ‖d n‖ * r ^ n * ((k : ℝ) + 2) ^ n ≤
        (C : ℝ) * (n.factorial : ℝ) * ((k : ℝ) + 2) ^ n := by
      calc ‖d n‖ * r ^ n * ((k : ℝ) + 2) ^ n = ‖d n‖ * (r * ((k : ℝ) + 2)) ^ n := by
            rw [mul_pow]; ring
        _ ≤ ‖d n‖ * ((k : ℝ) + 1) ^ n := by gcongr
        _ ≤ _ := hCn
    have e2 : ‖d n‖ * r ^ n ≤ (C : ℝ) * (n.factorial : ℝ) := le_of_mul_le_mul_right e1 hp2
    rw [norm_div, Complex.norm_natCast, div_mul_eq_mul_div, div_le_iff₀ hf]
    nlinarith [mul_nonneg (norm_nonneg (d 0)) hf.le]

end ERHCauchyBridge

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h K _ _
  intro T G r hr hr1
  exact ERHCauchyBridge.bound (fun n => iteratedDeriv n G 0) (h K) r hr hr1
