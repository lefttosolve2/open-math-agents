import OMAStatements.S_mo_338042

namespace OMA.X_mo_338042

open Filter MeasureTheory Set
open scoped Topology

private lemma period_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private noncomputable def c (f : ℝ → ℂ) (n : ℤ) : ℂ := fourierCoeffOn period_pos f n

private lemma tendsto_coeff (f : ℝ → ℂ) (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ ‖c f n‖) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    hf.norm.continuousOn
  have hLp : MemLp f 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hf.aestronglyMeasurable M
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun x hx ↦ hM ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
  have hs := (hasSum_sq_fourierCoeffOn period_pos hLp).summable.tendsto_cofinite_zero
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℤ)) atTop cofinite :=
    Nat.cast_injective.tendsto_cofinite.mono_left atTop_le_cofinite
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hs.comp hcast)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), c] using h

private lemma periodic_deriv {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hp : Function.Periodic f (2 * Real.pi)) : Function.Periodic (deriv f) (2 * Real.pi) := by
  intro x
  have h := (hf (x + 2 * Real.pi)).hasDerivAt.comp_add_const x (2 * Real.pi)
  have hfun : (fun x : ℝ ↦ f (x + 2 * Real.pi)) = f := funext hp
  rw [hfun] at h
  exact h.deriv.symm

private lemma coeff_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) {n : ℕ} (hn : n ≠ 0) :
    ‖c (deriv f) n‖ = (n : ℝ) * ‖c f n‖ := by
  have hpos : (0 : ℝ) < 2 * Real.pi := period_pos
  have hfun : f (2 * Real.pi) = f 0 := by simpa using hp 0
  have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hfd : ContDiff ℝ 0 (deriv f) := (show ContDiff ℝ (0 + 1) f by simpa using hf).deriv'
  have h := fourierCoeffOn_of_hasDerivAt period_pos (f := f) (n := (n : ℤ))
    (by exact_mod_cast hn)
    (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt)
    (hfd.continuous.intervalIntegrable _ _)
  change c f n = _ at h
  rw [hfun, sub_self, mul_zero, zero_sub] at h
  change c f n = 1 / (-2 * Real.pi * Complex.I * (↑(n : ℤ) : ℂ)) *
    -((↑(2 * Real.pi) - ↑(0 : ℝ)) * c (deriv f) n) at h
  simp only [Complex.ofReal_zero, sub_zero] at h
  push_cast at h
  have hpi : (↑Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : c (deriv f) n = ((n : ℂ) * Complex.I) * c f n := by
    field_simp [hpi, Complex.I_ne_zero, hnz] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm
  rw [he]
  simp

private lemma decay (k : ℕ) (f : ℝ → ℂ)
    (hp : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ k f) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * ‖c f n‖) atTop (𝓝 0) := by
  induction k generalizing f with
  | zero => simpa using tendsto_coeff f hf.continuous
  | succ k ih =>
      have hfd : ContDiff ℝ k (deriv f) := hf.deriv'
      have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (Nat.succ_pos k))
      have hpd := periodic_deriv (h1.differentiable (by simp)) hp
      apply (ih (deriv f) hpd hfd).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [coeff_deriv h1 hp hn.ne', pow_succ]
      ring

end OMA.X_mo_338042

open OMA.X_mo_338042 in
theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g _ hgp hf hg
  have hp : Function.Periodic (fun x ↦ (f (g x) : ℂ)) (2 * Real.pi) :=
    fun x ↦ by simpa only using congrArg (fun t : ℝ ↦ (f t : ℂ)) (hgp x)
  have hfg : ContDiff ℝ k (fun x ↦ (f (g x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hf.comp hg)
  exact decay k _ hp hfg
