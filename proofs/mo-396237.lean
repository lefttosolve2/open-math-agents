import OMAStatements.S_mo_396237
import Mathlib

-- Problem: Selberg symmetry formula  L*Lambda + Lambda*Lambda = L^2 * mu
-- Upstream: statements/mo-396237.lean (declaration OMA.S_mo_396237.main)
-- Credit: @taka12167

namespace OMA.M396237

open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

lemma log_pmul_mul (f g : ArithmeticFunction ℝ) :
    log.pmul (f * g) = (log.pmul f) * g + f * (log.pmul g) := by
  ext n
  simp only [pmul_apply, ArithmeticFunction.add_apply, mul_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hxn, hn⟩ := Nat.mem_divisorsAntidiagonal.1 hx
  have h1 : (x.1 : ℝ) ≠ 0 := by
    have : x.1 ≠ 0 := fun h => hn (by rw [← hxn, h, zero_mul])
    exact_mod_cast this
  have h2 : (x.2 : ℝ) ≠ 0 := by
    have : x.2 ≠ 0 := fun h => hn (by rw [← hxn, h, mul_zero])
    exact_mod_cast this
  simp only [log_apply]
  rw [← hxn, Nat.cast_mul, Real.log_mul h1 h2]
  ring

lemma log_pmul_zeta : log.pmul (ζ : ArithmeticFunction ℝ) = log := by
  ext n
  rw [pmul_apply, natCoe_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [zeta_apply_ne hn.ne', Nat.cast_one, mul_one]

lemma key : (log.pmul log) * (μ : ArithmeticFunction ℝ) = log.pmul vonMangoldt + vonMangoldt * vonMangoldt := by
  have h : log.pmul log = (log.pmul vonMangoldt) * (ζ : ArithmeticFunction ℝ) + vonMangoldt * log := by
    conv_lhs => rw [show (log.pmul log) = log.pmul (vonMangoldt * (ζ : ArithmeticFunction ℝ)) by
      rw [vonMangoldt_mul_zeta]]
    rw [log_pmul_mul, log_pmul_zeta]
  rw [h, add_mul, mul_assoc, mul_assoc, coe_zeta_mul_coe_moebius, mul_one,
    log_mul_moebius_eq_vonMangoldt]

end OMA.M396237

open OMA.M396237 ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

theorem OMA.solution : type_of% @OMA.S_mo_396237.main := by
  intro n _
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) key
  simp only [ArithmeticFunction.add_apply, mul_apply, pmul_apply, log_apply, intCoe_apply] at h
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => Real.log a * Real.log a * (μ b : ℝ)),
    Nat.sum_divisorsAntidiagonal (f := fun a b => vonMangoldt a * vonMangoldt b)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring
