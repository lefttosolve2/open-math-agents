import OMAStatements.S_mo_480673
import Mathlib
open OMA.S_mo_480673
open Real
namespace OMAAux_S_mo_480673
lemma int_exp (k : ℤ) : ∫ x in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * (k : ℂ) * x) =
    if k = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (2 * π * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.two_pi_I_ne_zero (Int.cast_ne_zero.mpr h)
    rw [integral_exp_mul_complex hc]
    have e : Complex.exp (2 * π * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, mul_comm]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [e, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
theorem main_aux :
    ∀ N : ℕ, ∫ x in (0 : ℝ)..1,
      ‖∑ n ∈ Finset.range (N + 1), Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖
        ^ 2 = N + 1  := by
  intro N
  set s := Finset.range (N + 1) with hs
  have pt : ∀ x : ℝ, ((‖∑ n ∈ s, Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, Complex.exp (2 * π * Complex.I * (((2 ^ n - 2 ^ m : ℤ)) : ℂ) * x) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  have main : ((∫ x in (0 : ℝ)..1, ‖∑ n ∈ s, Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ) + 1 := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [pt]
    have cont : ∀ k : ℤ, Continuous fun x : ℝ => Complex.exp (2 * π * Complex.I * (k : ℂ) * x) :=
      fun k => by fun_prop
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      (continuous_finsetSum _ fun m _ => cont _).intervalIntegrable _ _)]
    have inner : ∀ n ∈ s, (∫ x in (0 : ℝ)..1, ∑ m ∈ s, Complex.exp (2 * π * Complex.I * (((2 ^ n - 2 ^ m : ℤ)) : ℂ) * x)) = 1 := by
      intro n hn
      rw [intervalIntegral.integral_finsetSum (fun m _ => (cont _).intervalIntegrable _ _)]
      simp only [int_exp]
      have iff : ∀ m : ℕ, ((2 : ℤ) ^ n - 2 ^ m = 0) ↔ n = m := by
        intro m
        rw [sub_eq_zero]
        exact ⟨fun h => pow_right_injective₀ (by norm_num : (0 : ℤ) < 2) (by norm_num) h, fun h => h ▸ rfl⟩
      simp only [iff]
      rw [Finset.sum_ite_eq, if_pos hn]
    rw [Finset.sum_congr rfl inner, Finset.sum_const, hs, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
  exact_mod_cast main
end OMAAux_S_mo_480673

theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by exact @OMAAux_S_mo_480673.main_aux
