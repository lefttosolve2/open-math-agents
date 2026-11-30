import OMAStatements.S_mo_480673
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Basic

-- Problem: the L² norm of ∑ e(2^n x) on [0, 1] (MathOverflow 480673)
-- Upstream: formal-conjectures statements/mo-480673.lean (declaration OMA.S_mo_480673.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- |∑ a_n|² = ∑_{m,n} e((2^m - 2^n) x), and ∫_0^1 e(k x) dx = [k = 0] for integers k;
-- 2^m = 2^n only for m = n, so N + 1 diagonal terms remain.

namespace OMA.P480673

open Real

theorem intE (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * k * (x : ℂ)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, show (2 * π * Complex.I * k : ℂ) = k * (2 * π * Complex.I)
        by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]
    simp

theorem term (m n : ℕ) (x : ℝ) :
    Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ m * x : ℝ) : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))) =
      Complex.exp (2 * π * Complex.I * (((2 : ℤ) ^ m - 2 ^ n : ℤ) : ℂ) * (x : ℂ)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

end OMA.P480673

open OMA.P480673 Real in
theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  set S : ℝ → ℂ := fun x => ∑ n ∈ Finset.range (N + 1),
    Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) with hS
  have key : ((∫ x in (0 : ℝ)..1, ‖S x‖ ^ 2 : ℝ) : ℂ) = ((N + 1 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have e : ∀ x : ℝ, (((‖S x‖ ^ 2 : ℝ)) : ℂ) = ∑ m ∈ Finset.range (N + 1),
        ∑ n ∈ Finset.range (N + 1),
          Complex.exp (2 * π * Complex.I * (((2 : ℤ) ^ m - 2 ^ n : ℤ) : ℂ) * (x : ℂ)) := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.mul_conj', hS, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => term m n x
    simp_rw [e]
    rw [intervalIntegral.integral_finset_sum]
    · simp_rw [fun m => intervalIntegral.integral_finset_sum (μ := MeasureTheory.volume)
        (a := 0) (b := 1) (s := Finset.range (N + 1))
        (f := fun n x => Complex.exp (2 * π * Complex.I * (((2 : ℤ) ^ m - 2 ^ n : ℤ) : ℂ) *
          (x : ℂ))) (fun n _ => by apply Continuous.intervalIntegrable; fun_prop)]
      simp_rw [intE]
      have hinj : ∀ m n : ℕ, ((2 : ℤ) ^ m - 2 ^ n = 0 ↔ m = n) := by
        intro m n
        rw [sub_eq_zero]
        constructor
        · intro h
          have h' : (2 : ℕ) ^ m = 2 ^ n := by exact_mod_cast h
          exact Nat.pow_right_injective le_rfl h'
        · rintro rfl; rfl
      simp_rw [hinj]
      rw [Finset.sum_congr rfl (fun m hm =>
        (Finset.sum_ite_eq (Finset.range (N + 1)) m (fun _ => (1 : ℂ))).trans (if_pos hm))]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      ring
    · intro m _
      apply Continuous.intervalIntegrable
      fun_prop
  have k2 : (∫ x in (0 : ℝ)..1, ‖S x‖ ^ 2) = (N : ℝ) + 1 := by
    have := key
    push_cast at this
    exact_mod_cast this
  exact k2
