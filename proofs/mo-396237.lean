import OMAStatements.S_mo_396237
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

-- Multiplication by log is a derivation for Dirichlet convolution.
private lemma logRule (f g : ArithmeticFunction ℝ) :
    log.pmul (f * g) = log.pmul f * g + f * log.pmul g := by
  ext n
  simp only [pmul_apply, log_apply, mul_apply, ArithmeticFunction.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a, b⟩ hab
  obtain ⟨h, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  change a * b = n at h
  subst n
  have ha : a ≠ 0 := left_ne_zero_of_mul hn
  have hb : b ≠ 0 := right_ne_zero_of_mul hn
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

-- Differentiate Λ * ζ = log, then convolve both sides with μ.
theorem OMA.solution : type_of% @OMA.S_mo_396237.main := by
  intro n _
  have h := logRule Λ (ζ : ArithmeticFunction ℝ)
  rw [vonMangoldt_mul_zeta, pmul_zeta] at h
  have identity := congrArg (fun f : ArithmeticFunction ℝ => f * (μ : ArithmeticFunction ℝ)) h
  rw [add_mul, mul_assoc, coe_zeta_mul_coe_moebius, mul_one, mul_assoc,
    log_mul_moebius_eq_vonMangoldt] at identity
  have hn := DFunLike.congr_fun identity.symm n
  simp only [ArithmeticFunction.add_apply, pmul_apply, log_apply, mul_apply, intCoe_apply] at hn
  rw [Nat.sum_divisorsAntidiagonal (fun i j => Λ i * Λ j),
      Nat.sum_divisorsAntidiagonal (fun i j => Real.log i * Real.log i * (μ j : ℝ))] at hn
  simpa only [sq] using hn
