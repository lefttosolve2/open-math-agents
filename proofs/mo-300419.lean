import OMAStatements.S_mo_300419
import Mathlib

/-!
Direct verification of each component.  The cotangent sequence is checked by hand
(injectivity of alpha is equivalent to `c ≠ 0`), the conormal derivative is computed
through coefficients (`coeff_derivative`, `coeff_mul_X_pow'`), the logarithmic derivative
identity is a `ring` identity after the product rule, and the `ZMod` facts come from
`ZMod.intCast_eq_intCast_iff_dvd_sub`.
-/

open Polynomial OMA.S_mo_300419 in
theorem OMA.solution : type_of% @OMA.S_mo_300419.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V_W V_Z _ _ _ gStar c
    have hcomplex : ∀ x, cotangentBeta K gStar (cotangentAlpha gStar c x) = 0 := by
      intro x
      show gStar x.2 + gStar (-x.2) = 0
      rw [map_neg, add_neg_cancel]
    have hsurj : Function.Surjective (cotangentBeta K gStar) := by
      intro v
      refine ⟨((0, v), 0), ?_⟩
      show v + gStar 0 = v
      rw [map_zero, add_zero]
    refine ⟨hcomplex, hsurj, ?_⟩
    constructor
    · rintro ⟨hinj, -, -⟩ hc
      have h0 : cotangentAlpha gStar c ((1 : K), (0 : V_W)) = cotangentAlpha gStar c (0, 0) := by
        show ((c * 1, gStar 0), -(0 : V_W)) = ((c * 0, gStar 0), -(0 : V_W))
        rw [hc, zero_mul, zero_mul]
      have h1 : (1 : K) = 0 := congrArg Prod.fst (hinj h0)
      exact one_ne_zero h1
    · intro hc
      refine ⟨?_, hsurj, ?_⟩
      · intro x y h
        have h1 : c * x.1 = c * y.1 := congrArg (fun t => t.1.1) h
        have h2 : -x.2 = -y.2 := congrArg (fun t => t.2) h
        exact Prod.ext (mul_left_cancel₀ hc h1) (neg_injective h2)
      · intro y
        constructor
        · intro hy
          have hy' : y.1.2 + gStar y.2 = 0 := hy
          refine ⟨(c⁻¹ * y.1.1, -y.2), ?_⟩
          have e1 : c * (c⁻¹ * y.1.1) = y.1.1 := mul_inv_cancel_left₀ hc _
          have e2 : gStar (-y.2) = y.1.2 := by
            rw [map_neg]
            exact neg_eq_of_add_eq_zero_left hy'
          have e3 : - -y.2 = y.2 := neg_neg _
          exact Prod.ext (Prod.ext e1 e2) e3
        · rintro ⟨x, rfl⟩
          exact hcomplex x
  · intro K _ u hu
    have key : ∀ e : ℕ, conormalDerivCoeff u e = if e ≤ 1 then u.coeff (1 - e) else 0 := by
      intro e
      unfold conormalDerivCoeff
      rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_mul_X_pow']
      simp
    have h1 : conormalDerivCoeff u 1 = u.eval 0 := by
      rw [key]
      simp
      exact coeff_zero_eq_eval_zero u
    have h2 : ∀ e : ℕ, 2 ≤ e → conormalDerivCoeff u e = 0 := by
      intro e he
      rw [key, if_neg (by omega)]
    refine ⟨h1, h2, ?_⟩
    intro e he
    constructor
    · intro h
      by_contra hne
      exact h (h2 e (by omega))
    · rintro rfl
      rw [h1]
      exact hu
  · intro K _ u e he
    constructor
    · obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      unfold logDerivNumer
      rw [derivative_mul, derivative_X_pow, Nat.add_sub_cancel]
      ring
    · intro hu
      have h : (logDerivNumer u e).eval 0 = (e : K) * u.eval 0 := by
        simp [logDerivNumer]
      unfold logResidueAtZero
      rw [h]
      exact mul_div_cancel_right₀ _ hu
  · intro n e m
    simp [tameResidueMod]
  · intro n m
    rw [one_mul]
  · intro n e _
    show ((e : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) ↔ _
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
  · intro n hn h
    have h' : ((2 : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) := h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm] at h'
    rw [show (2 : ℤ) - 1 = 1 by norm_num] at h'
    have h3 := Int.eq_one_of_dvd_one (by omega) h'
    omega
