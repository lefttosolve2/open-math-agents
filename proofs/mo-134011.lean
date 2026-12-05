import OMAStatements.S_mo_134011
import Mathlib

/-!
(1) g(t) = L(t, y t) has derivative fderiv L (t, y t) (1, h) by the chain rule, and
φ(s) = vertical h (s, y s) is continuous. Forward: g * exp(-∫ φ) has zero derivative on (a, b),
so it is constant on [a, b] by the mean value theorem. Backward: g agrees near t with
g(a) * exp(∫ φ), whose derivative is g(t) * φ(t), and derivatives are unique.
(2) Compare coefficients, using that the coefficients of dx P are the derivatives of those of P.
(3) With m = natDegree H ≥ 2 and d = natDegree P, compare coefficients at d + m - 1: this gives
lc(P) * lc(H) * (d - m) = 0, so d = m.
(4) H = P = Y^(N+1) has constant coefficients.
-/

open OMA.S_mo_134011 Real Set Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_134011.main := by
  have hdx : ∀ (P : Bivar) (k : ℕ), (dx P).coeff k = derivative (P.coeff k) :=
    fun _ _ => Finsupp.mapRange_apply (hf := derivative_zero)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h L hh hL y hy a b hab hyd
    have hφ : Continuous (fun s => vertical h (s, y s)) := by
      unfold vertical
      exact ((hh.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk hy)).clm_apply
        continuous_const
    have hΦ : ∀ t, HasDerivAt (fun u => ∫ s in a..u, vertical h (s, y s))
        (vertical h (t, y t)) t :=
      fun t => (hφ.integral_hasStrictDerivAt a t).hasDerivAt
    have hΦc : Continuous (fun u => ∫ s in a..u, vertical h (s, y s)) :=
      continuous_iff_continuousAt.2 fun s => (hΦ s).continuousAt
    have hg' : ∀ t ∈ Ioo a b, HasDerivAt (fun s => L (s, y s))
        (fderiv ℝ L (t, y t) (1, h (t, y t))) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => (s, y s)) ((1 : ℝ), h (t, y t)) t :=
        (hasDerivAt_id t).prodMk (hyd t ht)
      exact ((hL.differentiable one_ne_zero) (t, y t)).hasFDerivAt.comp_hasDerivAt t h1
    have hgc : Continuous (fun s => L (s, y s)) := hL.continuous.comp (continuous_id.prodMk hy)
    constructor
    · intro hode t ht
      have hFc : ContinuousOn
          (fun s => L (s, y s) * exp (-∫ u in a..s, vertical h (u, y u))) (Icc a b) :=
        (hgc.mul (Real.continuous_exp.comp hΦc.neg)).continuousOn
      have hFd : ∀ s ∈ Ioo a b, HasDerivAt
          (fun s => L (s, y s) * exp (-∫ u in a..s, vertical h (u, y u))) 0 s := by
        intro s hs
        refine ((hg' s hs).mul ((hΦ s).neg.exp)).congr_deriv ?_
        rw [hode s hs]
        ring
      have key : ∀ t ∈ Icc a b,
          L (t, y t) * exp (-∫ u in a..t, vertical h (u, y u)) = L (a, y a) := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with hat | hat
        · subst hat
          simp
        · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope _ (fun _ => (0 : ℝ)) hat
            (hFc.mono (Icc_subset_Icc_right ht.2)) (fun x hx => hFd x ⟨hx.1, hx.2.trans_le ht.2⟩)
          rw [eq_div_iff (sub_ne_zero.2 hat.ne')] at hc
          simp only [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one, zero_mul] at hc
          linarith
      calc L (t, y t) = L (t, y t) * exp (-∫ u in a..t, vertical h (u, y u)) *
            exp (∫ u in a..t, vertical h (u, y u)) := by
            rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        _ = L (a, y a) * exp (∫ u in a..t, vertical h (u, y u)) := by rw [key t ht]
    · intro hsol t ht
      have hR : HasDerivAt (fun s => L (a, y a) * exp (∫ u in a..s, vertical h (u, y u)))
          (L (a, y a) * (exp (∫ u in a..t, vertical h (u, y u)) * vertical h (t, y t))) t :=
        ((hΦ t).exp).const_mul _
      have hev : (fun s => L (s, y s)) =ᶠ[nhds t]
          (fun s => L (a, y a) * exp (∫ u in a..s, vertical h (u, y u))) :=
        Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs => hsol s hs
      rw [(hg' t ht).unique (hR.congr_of_eventuallyEq hev), hsol t (Ioo_subset_Icc_self ht)]
      ring
  · intro H P
    rw [Polynomial.ext_iff]
    simp only [coeff_add, coeff_mul, coeff_derivative, hdx]
  · intro H P hH hP hEq
    obtain ⟨k, hk⟩ : ∃ k, H.natDegree = k + 2 := ⟨H.natDegree - 2, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d := ⟨_, rfl⟩
    have hc := congrArg (fun Q => Q.coeff (d + (k + 1))) hEq
    simp only [coeff_add] at hc
    have h1 : (dx P).coeff (d + (k + 1)) = 0 := by
      rw [hdx, coeff_eq_zero_of_natDegree_lt (by omega), derivative_zero]
    have h3 : (P * derivative H).coeff (d + (k + 1)) =
        P.coeff d * (H.coeff (k + 2) * (((k + 1 : ℕ) : ℝ[X]) + 1)) := by
      rw [coeff_mul_add_eq_of_natDegree_le hd.le (by have := natDegree_derivative_le H; omega),
        coeff_derivative]
    have h2 : (H * derivative P).coeff (d + (k + 1)) =
        H.coeff (k + 2) * (P.coeff d * (d : ℝ[X])) := by
      rcases d with _ | e
      · rw [derivative_of_natDegree_zero hd, mul_zero, coeff_zero]
        simp
      · have hle : (derivative P).natDegree ≤ e := by
          have := natDegree_derivative_le P
          omega
        rw [show e + 1 + (k + 1) = (k + 2) + e by omega, coeff_mul_add_eq_of_natDegree_le hk.le hle,
          coeff_derivative]
        simp only [Nat.cast_add, Nat.cast_one]
    rw [h1, h2, h3, zero_add] at hc
    have hPd : P.coeff d ≠ 0 := by
      rw [← hd]
      exact leadingCoeff_ne_zero.2 hP
    have hHk : H.coeff (k + 2) ≠ 0 := by
      rw [← hk]
      exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hk)
    have hmul : P.coeff d * H.coeff (k + 2) * ((d : ℝ[X]) - (((k + 1 : ℕ) : ℝ[X]) + 1)) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.1 hmul with h0 | h0
    · exact absurd h0 (mul_ne_zero hPd hHk)
    · rw [sub_eq_zero] at h0
      have h6 : d = k + 1 + 1 := by exact_mod_cast h0
      omega
  · intro N
    refine ⟨X ^ (N + 1), X ^ (N + 1), pow_ne_zero _ X_ne_zero,
      by rw [natDegree_X_pow]; omega, ?_⟩
    have h0 : dx (X ^ (N + 1) : Bivar) = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [hdx, coeff_X_pow, coeff_zero]
      split_ifs <;> simp
    rw [h0, zero_add]
