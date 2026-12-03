import OMAStatements.S_mo_373689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  have hd : Differentiable ℝ f := h1.differentiable (by norm_num)
  have hc : Continuous (deriv f) := h1.continuous_deriv le_rfl
  set g : ℝ → ℝ := fun t => (f t) ^ 2 + (deriv f t) ^ 2 with hg
  have hgc : Continuous g := (hd.continuous.pow 2).add (hc.pow 2)
  have hg0 : ∀ t, 0 ≤ g t := fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgper : Function.Periodic g ℓ := by
    intro t
    have h2 : deriv f (t + ℓ) = deriv f t := by
      have e : (fun s => f (s + ℓ)) = f := funext hper
      have h3 := (hd (t + ℓ)).hasDerivAt.comp_add_const t ℓ
      rw [e] at h3
      exact h3.deriv.symm
    simp only [hg, hper t, h2]
  have hE : ∫ t in x..x + ℓ, g t = ∫ t in (0 : ℝ)..ℓ, g t := by
    simpa using hgper.intervalIntegral_add_eq x 0
  change f x ^ 2 ≤ (ℓ / 2 + 2 / ℓ) * ∫ t in (0 : ℝ)..ℓ, g t
  set E := ∫ t in (0 : ℝ)..ℓ, g t with hEdef
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg hℓ.le (fun t _ => hg0 t)
  have key : ∀ y ∈ Set.Icc x (x + ℓ), f x ^ 2 ≤ f y ^ 2 + E := by
    intro y hy
    have hcont : Continuous (fun t => 2 * f t * deriv f t) :=
      (continuous_const.mul hd.continuous).mul hc
    have hftc : ∫ t in x..y, 2 * f t * deriv f t = f y ^ 2 - f x ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f t ^ 2)
        (f' := fun t => 2 * f t * deriv f t) ?_ (hcont.intervalIntegrable _ _)
      intro t _
      exact ((hd t).hasDerivAt.pow 2).congr_deriv (by norm_num)
    have hbound : ∫ t in x..y, -(2 * f t * deriv f t) ≤ ∫ t in x..y, g t := by
      apply intervalIntegral.integral_mono_on hy.1
      · exact hcont.neg.intervalIntegrable _ _
      · exact hgc.intervalIntegrable _ _
      · intro t _
        simp only [hg]
        nlinarith [sq_nonneg (f t + deriv f t)]
    rw [intervalIntegral.integral_neg, hftc] at hbound
    have hmono : ∫ t in x..y, g t ≤ ∫ t in x..x + ℓ, g t :=
      intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        (Filter.Eventually.of_forall hg0) (hgc.intervalIntegrable _ _)
    linarith
  have hint : ∫ _y in x..x + ℓ, f x ^ 2 ≤ ∫ y in x..x + ℓ, (g y + E) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact intervalIntegrable_const
    · exact (hgc.add continuous_const).intervalIntegrable _ _
    · intro y hy
      have h4 : f y ^ 2 ≤ g y := le_add_of_nonneg_right (sq_nonneg _)
      linarith [key y hy]
  rw [intervalIntegral.integral_add (hgc.intervalIntegrable _ _) intervalIntegrable_const,
    hE] at hint
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hint
  have h5 : 0 ≤ (ℓ / 2 + 2 / ℓ) * E * ℓ - (E + ℓ * E) := by
    have h6 : (ℓ / 2 + 2 / ℓ) * E * ℓ - (E + ℓ * E) = ((ℓ - 1) ^ 2 + 1) * E / 2 := by
      field_simp
      ring
    rw [h6]
    exact div_nonneg (mul_nonneg (by positivity) hE0) (by norm_num)
  exact le_of_mul_le_mul_left (by nlinarith) hℓ
