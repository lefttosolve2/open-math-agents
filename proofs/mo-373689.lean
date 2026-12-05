import OMAStatements.S_mo_373689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hc : Continuous f := hf.continuous
  have hc' : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hper' : ∀ t, deriv f (t + ℓ) = deriv f t := by
    intro t
    have h0 : (fun s => f (s + ℓ)) = f := funext hper
    rw [← deriv_comp_add_const, h0]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ t, g t = f t ^ 2 + deriv f t ^ 2 :=
    ⟨fun t => f t ^ 2 + deriv f t ^ 2, fun t => rfl⟩
  have hgc : Continuous g := by
    have h0 : g = fun t => f t ^ 2 + deriv f t ^ 2 := funext hg
    rw [h0]
    exact (hc.pow 2).add (hc'.pow 2)
  have hgper : Function.Periodic g ℓ := fun t => by
    rw [hg, hg, hper t, hper' t]
  have hg0 : ∀ t, 0 ≤ g t := fun t => by
    rw [hg]; positivity
  have hpc : Continuous fun t => deriv f t * f t + f t * deriv f t :=
    (hc'.mul hc).add (hc.mul hc')
  have hgoal : ∫ t in (0 : ℝ)..ℓ, ((f t) ^ 2 + (deriv f t) ^ 2) = ∫ t in (0 : ℝ)..ℓ, g t := by
    simp only [hg]
  rw [hgoal]
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫ t in (0 : ℝ)..ℓ, g t := ⟨_, rfl⟩
  rw [← hIdef]
  have hI : ∫ t in (x - ℓ)..x, g t = I := by
    have h := hgper.intervalIntegral_add_eq (x - ℓ) 0
    rw [sub_add_cancel, zero_add] at h
    exact h.trans hIdef.symm
  have hI0 : 0 ≤ I := by
    rw [hIdef]
    exact intervalIntegral.integral_nonneg hℓ.le (fun t _ => hg0 t)
  have hmain : ∀ y ∈ Set.Icc (x - ℓ) x, f x ^ 2 - I ≤ f y ^ 2 := by
    intro y hy
    have hFTC : ∫ t in y..x, (deriv f t * f t + f t * deriv f t) = f x * f x - f y * f y := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t _
        exact (hdiff t).hasDerivAt.mul (hdiff t).hasDerivAt
      · exact hpc.intervalIntegrable _ _
    have h1 : ∫ t in y..x, (deriv f t * f t + f t * deriv f t) ≤ ∫ t in y..x, g t := by
      apply intervalIntegral.integral_mono_on hy.2 (hpc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)
      intro t _
      show deriv f t * f t + f t * deriv f t ≤ g t
      rw [hg]
      nlinarith [sq_nonneg (f t - deriv f t)]
    have h2 : (∫ t in (x - ℓ)..y, g t) + ∫ t in y..x, g t = ∫ t in (x - ℓ)..x, g t :=
      intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)
    have h3 : 0 ≤ ∫ t in (x - ℓ)..y, g t :=
      intervalIntegral.integral_nonneg hy.1 (fun t _ => hg0 t)
    have e1 : f x * f x = f x ^ 2 := by ring
    have e2 : f y * f y = f y ^ 2 := by ring
    linarith
  have h4 : ∫ y in (x - ℓ)..x, (f x ^ 2 - I) ≤ ∫ y in (x - ℓ)..x, f y ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
      ((hc.pow 2).intervalIntegrable _ _)
    exact hmain
  have h5 : ∫ y in (x - ℓ)..x, f y ^ 2 ≤ ∫ y in (x - ℓ)..x, g y := by
    apply intervalIntegral.integral_mono_on (by linarith) ((hc.pow 2).intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)
    intro t _
    show f t ^ 2 ≤ g t
    rw [hg]
    nlinarith [sq_nonneg (deriv f t)]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h4
  have h6 : ℓ * (f x ^ 2 - I) ≤ I := by linarith
  have h7 : f x ^ 2 ≤ I + I / ℓ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hℓ]
    linarith [mul_comm ℓ (f x ^ 2 - I)]
  have h8 : (ℓ / 2 + 2 / ℓ) * I - (I + I / ℓ) = I * (((ℓ - 1) ^ 2 + 1) / (2 * ℓ)) := by
    field_simp
    ring
  have h9 : 0 ≤ I * (((ℓ - 1) ^ 2 + 1) / (2 * ℓ)) := mul_nonneg hI0 (by positivity)
  linarith
