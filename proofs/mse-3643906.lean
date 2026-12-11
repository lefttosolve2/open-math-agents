import OMAStatements.S_mse_3643906
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3643906.main := by
  intro θ n
  have hc : Complex.cos (θ : ℂ) = 2 * Complex.cos ((θ : ℂ) / 2) ^ 2 - 1 := by
    rw [← Complex.cos_two_mul]
    ring_nf
  have hs : Complex.sin (θ : ℂ) = 2 * Complex.sin ((θ : ℂ) / 2) * Complex.cos ((θ : ℂ) / 2) := by
    rw [← Complex.sin_two_mul]
    ring_nf
  have h1 : 1 + Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ) = 2 * Complex.cos ((θ : ℂ) / 2) * (Complex.cos (-((θ : ℂ) / 2)) + Complex.sin (-((θ : ℂ) / 2)) * Complex.I) := by
    rw [Complex.cos_neg, Complex.sin_neg, hc, hs]
    ring
  rw [h1, mul_pow, Complex.cos_add_sin_mul_I_pow, mul_pow]
  have e : (n : ℂ) * -((θ : ℂ) / 2) = -((n : ℂ) * θ / 2) := by ring
  rw [e, Complex.cos_neg, Complex.sin_neg]
  ring
