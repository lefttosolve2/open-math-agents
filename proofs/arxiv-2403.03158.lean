import OMAStatements.S_arxiv_2403_03158
import Mathlib

-- Problem: arXiv 2403.03158, Lemma Lem:cplus
-- Credit: @yhay81
-- Proof: with f = r^alpha, G = f'^2 + (f - 1) f'' and H = (f - 1) f', the function
-- Phi = G (2 - r)^2 + 2 H (2 - r) + (f - 1)^2 has Phi' = (3 f' f'' + (f - 1) f''') (2 - r)^2, so
-- c+ = Phi(2) - Phi(1) = (2^alpha - 1)^2 - alpha^2 and alpha^2 + c+ = (2^alpha - 1)^2 > 0.

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158.main := by
  intro α hα _
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun r => r ^ α := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f : ℝ → ℝ, f = fun r => α * r ^ (α - 1) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f : ℝ → ℝ, f = fun r => α * (α - 1) * r ^ (α - 2) := ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ f : ℝ → ℝ, f = fun r => α * (α - 1) * (α - 2) * r ^ (α - 3) := ⟨_, rfl⟩
  have d0 : ∀ r : ℝ, 0 < r → HasDerivAt f (f1 r) r := by
    intro r hr
    rw [hf, hf1]
    exact Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have d1 : ∀ r : ℝ, 0 < r → HasDerivAt f1 (f2 r) r := by
    intro r hr
    have := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hr.ne')).const_mul α
    rw [hf1, hf2]
    show HasDerivAt (fun r => α * r ^ (α - 1)) (α * (α - 1) * r ^ (α - 2)) r
    exact this.congr_deriv (by rw [show α - 1 - 1 = α - 2 by ring]; ring)
  have d2 : ∀ r : ℝ, 0 < r → HasDerivAt f2 (f3 r) r := by
    intro r hr
    have := (Real.hasDerivAt_rpow_const (p := α - 2) (Or.inl hr.ne')).const_mul (α * (α - 1))
    rw [hf2, hf3]
    show HasDerivAt (fun r => α * (α - 1) * r ^ (α - 2)) (α * (α - 1) * (α - 2) * r ^ (α - 3)) r
    exact this.congr_deriv (by rw [show α - 2 - 1 = α - 3 by ring]; ring)
  set Φ : ℝ → ℝ := fun r => (f1 r ^ 2 + (f r - 1) * f2 r) * (2 - r) ^ 2 +
    2 * ((f r - 1) * f1 r) * (2 - r) + (f r - 1) ^ 2 with hΦ
  have dΦ : ∀ r ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt Φ
      ((3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
        (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2) r := by
    intro r hr
    rw [Set.uIcc_of_le (by norm_num)] at hr
    have hr0 : 0 < r := by linarith [hr.1]
    have a0 := d0 r hr0
    have a1 := d1 r hr0
    have a2 := d2 r hr0
    have hl : HasDerivAt (fun r : ℝ => 2 - r) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub 2
    have := ((((a1.pow 2).add ((a0.sub_const 1).mul a2)).mul (hl.pow 2)).add
      (((((a0.sub_const 1).mul a1).const_mul 2).mul hl))).add ((a0.sub_const 1).pow 2)
    refine this.congr_deriv ?_
    subst hf hf1 hf2 hf3
    simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  have hcont : ∀ p : ℝ, ContinuousOn (fun r : ℝ => r ^ p) (Set.uIcc 1 2) := by
    intro p
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    left; simp only [id]; linarith [hx.1]
  have hint : IntervalIntegrable (fun r : ℝ =>
      (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
        (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2) MeasureTheory.volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    have h1 := hcont (α - 1); have h2 := hcont (α - 2); have h3 := hcont α; have h4 := hcont (α - 3)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dΦ hint]
  simp only [hΦ, hf, hf1, hf2, Real.one_rpow]
  have h2 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  nlinarith
