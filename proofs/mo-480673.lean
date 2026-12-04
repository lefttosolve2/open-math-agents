import OMAStatements.S_mo_480673
import Mathlib

namespace OMA.P_mo_480673

open OMA.S_mo_480673 Real
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  apply Complex.ofReal_inj.mp
  rw [← intervalIntegral.integral_ofReal]
  have hintegrand : ∀ x : ℝ,
      ((‖∑ n ∈ Finset.range (N + 1),
          Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        Complex.exp (2 * π * Complex.I * ((((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x : ℝ) : ℂ)) := by
    intro x
    let S : ℂ := ∑ n ∈ Finset.range (N + 1),
      Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))
    have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    simp only [S, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * (π : ℂ) * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) =
        -(2 * (π : ℂ) * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) := by
      simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hintegrand]
  have hcont : ∀ (a : ℝ), Continuous fun x : ℝ =>
      Complex.exp (2 * π * Complex.I * ((a * x : ℝ) : ℂ)) := by
    intro a
    fun_prop
  rw [intervalIntegral.integral_finsetSum]
  · have hinner : ∀ m ∈ Finset.range (N + 1),
        (∫ x in (0 : ℝ)..1, ∑ n ∈ Finset.range (N + 1),
          Complex.exp (2 * π * Complex.I * ((((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x : ℝ) : ℂ))) =
        (1 : ℂ) := by
      intro m hm
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_eq_single m]
        · simp
        · intro n _ hnm
          let k : ℤ := (2 : ℤ) ^ m - (2 : ℤ) ^ n
          have hk_ne : k ≠ 0 := by
            intro h0
            have heq : (2 : ℤ) ^ m = (2 : ℤ) ^ n := sub_eq_zero.mp h0
            have heqN : (2 : ℕ) ^ m = (2 : ℕ) ^ n := by exact_mod_cast heq
            exact hnm ((Nat.pow_right_injective (by norm_num : 2 ≤ 2) heqN).symm)
          have hkr : ((2 : ℝ) ^ m - (2 : ℝ) ^ n) = (k : ℝ) := by
            dsimp only [k]; push_cast; rfl
          let c : ℂ := 2 * π * Complex.I * (k : ℂ)
          have hc_ne : c ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
            · exact_mod_cast Real.pi_ne_zero
            · exact_mod_cast hk_ne
          have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
                (Complex.exp (c * (x : ℂ))) x := by
            intro x _
            have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
            have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
                (Complex.exp (c * (x : ℂ)) * c) x := h1.cexp
            refine (h2.div_const c).congr_deriv ?_
            exact mul_div_cancel_right₀ _ hc_ne
          have hfn_eq : (fun x : ℝ => Complex.exp
              (2 * π * Complex.I * ((((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x : ℝ) : ℂ))) =
              fun x : ℝ => Complex.exp (c * (x : ℂ)) := by
            ext x
            congr 1
            rw [hkr]
            push_cast
            dsimp only [c]
            ring
          rw [hfn_eq]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((by fun_prop : Continuous fun x : ℝ => Complex.exp (c * (x : ℂ))).intervalIntegrable 0 1)]
          have hexp1 : Complex.exp c = 1 := by
            have : c = (k : ℂ) * (2 * π * Complex.I) := by
              dsimp only [c]; ring
            rw [this, Complex.exp_int_mul_two_pi_mul_I]
          simp [hexp1, div_eq_mul_inv]
        · intro h; exact (h hm).elim
      · intro n _
        exact (hcont _).intervalIntegrable 0 1
    rw [Finset.sum_congr rfl hinner]
    simp
  · intro m _
    have hfn : (fun x : ℝ => ∑ n ∈ Finset.range (N + 1),
        Complex.exp (2 * π * Complex.I * ((((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x : ℝ) : ℂ))) =
        ∑ n ∈ Finset.range (N + 1), fun x : ℝ =>
        Complex.exp (2 * π * Complex.I * ((((2 : ℝ) ^ m - (2 : ℝ) ^ n) * x : ℝ) : ℂ)) := by
      ext x; simp
    rw [hfn]
    exact IntervalIntegrable.sum _ fun n _ => (hcont _).intervalIntegrable 0 1

end OMA.P_mo_480673

theorem OMA.solution : type_of% @OMA.S_mo_480673.main :=
  OMA.P_mo_480673.solution
