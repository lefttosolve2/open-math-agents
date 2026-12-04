import OMAStatements.S_mo_480673
import Mathlib

namespace OMA.P_mo_480673
open Real

theorem normsq_sum (N : ℕ) (x : ℝ) :
    ‖∑ n ∈ Finset.range (N + 1), Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2 =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        Real.cos (2 * π * ((2 : ℝ) ^ n - 2 ^ m) * x) := by
  set S := ∑ n ∈ Finset.range (N + 1), Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))
  have h1 : (‖S‖ ^ 2 : ℝ) = (S * (starRingEnd ℂ) S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : 2 * ↑π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ) +
      (starRingEnd ℂ) (2 * ↑π * Complex.I * (((2 : ℝ) ^ m * x : ℝ) : ℂ)) =
      ((2 * π * ((2 : ℝ) ^ n - 2 ^ m) * x : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  rw [this, Complex.exp_ofReal_mul_I_re]

theorem int_cos (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * π * (k : ℝ) * x) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * π * (k : ℝ)) ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
    simp only [mul_one, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
    have : Real.sin (2 * π * (k : ℝ)) = 0 := by
      have := Real.sin_int_mul_pi (2 * k)
      rw [← this]; congr 1; push_cast; ring
    rw [this, mul_zero]

end OMA.P_mo_480673

open Real OMA.P_mo_480673 in
theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  simp_rw [normsq_sum]
  rw [intervalIntegral.integral_finset_sum (fun n _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  have hin : ∀ n m : ℕ, ∫ x in (0 : ℝ)..1, Real.cos (2 * π * ((2 : ℝ) ^ n - 2 ^ m) * x) =
      if n = m then 1 else 0 := by
    intro n m
    have := int_cos ((2 : ℤ) ^ n - 2 ^ m)
    push_cast at this
    rw [this]
    congr 1
    apply propext
    constructor
    · intro h
      have : (2 : ℤ) ^ n = 2 ^ m := by linarith
      exact Nat.pow_right_injective le_rfl (by exact_mod_cast this)
    · rintro rfl; ring
  have hinner : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range (N + 1),
      Real.cos (2 * π * ((2 : ℝ) ^ n - 2 ^ m) * x) = ∑ m ∈ Finset.range (N + 1),
      ∫ x in (0 : ℝ)..1, Real.cos (2 * π * ((2 : ℝ) ^ n - 2 ^ m) * x) := fun n =>
    intervalIntegral.integral_finset_sum fun m _ => by
      apply Continuous.intervalIntegrable
      fun_prop
  simp_rw [hinner, hin]
  simp only [Finset.sum_ite_eq, Finset.mem_range, Finset.sum_boole]
  have hf : (Finset.range (N + 1)).filter (fun x => x ≤ N) = Finset.range (N + 1) := by
    ext x; simp [Finset.mem_filter, Finset.mem_range]
  simp [hf]
