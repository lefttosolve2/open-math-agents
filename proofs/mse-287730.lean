import OMAStatements.S_mse_287730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_287730.main := by
  intro n A B hA hB hAB
  have h1 : A * B + B * A = 0 := by
    calc A * B + B * A = (A + B) * (A + B) - A * A - B * B := by noncomm_ring
      _ = 0 := by rw [hAB, hA, hB]; abel
  have h2 : A * B + A * B * A = 0 := by
    calc A * B + A * B * A = A * (A * B + B * A) := by
          rw [mul_add, ← mul_assoc A A B, hA, ← mul_assoc]
      _ = 0 := by rw [h1, mul_zero]
  have h3 : A * B * A + B * A = 0 := by
    calc A * B * A + B * A = (A * B + B * A) * A := by
          rw [add_mul, mul_assoc B A A, hA]
      _ = 0 := by rw [h1, zero_mul]
  have key : A * B - B * A = (A * B + A * B * A) - (A * B * A + B * A) := by abel
  rw [h2, h3, sub_zero] at key
  have hc : A * B = B * A := sub_eq_zero.mp key
  have h4 : (2 : ℝ) • (A * B) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hc]
    exact h1
  have hAB0 : A * B = 0 := (smul_eq_zero.mp h4).resolve_left two_ne_zero
  refine ⟨hAB0, ?_⟩
  rw [← hc]
  exact hAB0
