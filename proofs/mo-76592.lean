import OMAStatements.S_mo_76592
import Mathlib

/-!
# Proof for MO 76592

Establishes the finite exponential-sum lower bound
`(S.card : ℝ) - ∑ i ∈ S, |θ i| ≤ ‖∑ i ∈ S, Complex.exp (Complex.I * θ i)‖`
by bounding `‖Complex.exp (Complex.I * t) - 1‖ ≤ |t|` via the Fundamental
Theorem of Calculus on `s ↦ Complex.exp (Complex.I * s)` and applying the
triangle inequality.
-/

/-- For every real phase `t`, `‖Complex.exp (Complex.I * t) - 1‖ ≤ |t|`. -/
private lemma norm_exp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
    intro s _
    have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) (Complex.I * 1) s :=
      hid.const_mul Complex.I
    have hexp := hmul.cexp
    simpa [mul_comm] using hexp
  have hnorm_deriv : ∀ s : ℝ, ‖Complex.I * Complex.exp (Complex.I * (s : ℂ))‖ = 1 := by
    intro s
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    have hre : (Complex.I * (s : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hint : IntervalIntegrable (fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ)))
      MeasureTheory.volume 0 t := by
    refine Continuous.intervalIntegrable ?_ 0 t
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hftc :
      (∫ s in (0 : ℝ)..t, Complex.I * Complex.exp (Complex.I * (s : ℂ))) =
        Complex.exp (Complex.I * (t : ℂ)) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  rw [← hftc]
  calc
    ‖∫ s in (0 : ℝ)..t, Complex.I * Complex.exp (Complex.I * (s : ℂ))‖
        ≤ |∫ s in (0 : ℝ)..t, ‖Complex.I * Complex.exp (Complex.I * (s : ℂ))‖| :=
          intervalIntegral.norm_integral_le_abs_integral_norm
    _ = |∫ _s in (0 : ℝ)..t, (1 : ℝ)| := by
          simp_rw [hnorm_deriv]
    _ = |t| := by simp

/-- Proof of `OMA.S_mo_76592.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have hsum_diff :
      (S.card : ℝ) - ‖∑ i ∈ S, (Complex.exp (Complex.I * (θ i : ℂ)) - 1)‖ ≤
        ‖∑ i ∈ S, Complex.exp (Complex.I * (θ i : ℂ))‖ := by
    have hcard : (S.card : ℝ) = ‖∑ _i ∈ S, (1 : ℂ)‖ := by
      simp [norm_natCast]
    have hrewrite :
        (∑ _i ∈ S, (1 : ℂ)) =
          (∑ i ∈ S, Complex.exp (Complex.I * (θ i : ℂ))) -
            ∑ i ∈ S, (Complex.exp (Complex.I * (θ i : ℂ)) - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have htri := norm_add_le (∑ i ∈ S, Complex.exp (Complex.I * (θ i : ℂ)))
      (-(∑ i ∈ S, (Complex.exp (Complex.I * (θ i : ℂ)) - 1)))
    rw [norm_neg, ← sub_eq_add_neg, ← hrewrite, ← hcard] at htri
    linarith
  have hbound :
      ‖∑ i ∈ S, (Complex.exp (Complex.I * (θ i : ℂ)) - 1)‖ ≤ ∑ i ∈ S, |θ i| := by
    calc
      ‖∑ i ∈ S, (Complex.exp (Complex.I * (θ i : ℂ)) - 1)‖
          ≤ ∑ i ∈ S, ‖Complex.exp (Complex.I * (θ i : ℂ)) - 1‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, |θ i| := Finset.sum_le_sum fun i _ => norm_exp_I_mul_sub_one_le (θ i)
  linarith
