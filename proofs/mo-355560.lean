import OMAStatements.S_mo_355560

open MeasureTheory Set
open scoped ContDiff Laplacian

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355560.main) := by
  intro H
  let h : ℝ → ℝ := fun x => x * Real.arctan x - (1 / 2 : ℝ) * Real.log (1 + x ^ 2)
  let u : ℝ → ℝ → ℝ := fun t x => t * h x
  let f : ℝ → ℝ → ℝ := fun t x => h x - t * (1 + x ^ 2)⁻¹
  let φ : ℝ → ℝ := fun _ => 1
  have h_pos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
  have h_ne : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x => (h_pos x).ne'
  have h_smooth : ContDiff ℝ ∞ h := by
    have h1 : ContDiff ℝ ∞ (fun x : ℝ => x * Real.arctan x) :=
      contDiff_id.mul Real.contDiff_arctan
    have h2 : ContDiff ℝ ∞ (fun x : ℝ => (1 / 2 : ℝ) * Real.log (1 + x ^ 2)) :=
      contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).log h_ne)
    exact h1.sub h2
  have hu_smooth : ContDiff ℝ ∞ (Function.uncurry u) := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * h p.2)
    exact contDiff_fst.mul (h_smooth.comp contDiff_snd)
  have hf_smooth : ContDiff ℝ ∞ (Function.uncurry f) := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ => h p.2 - p.1 * (1 + p.2 ^ 2)⁻¹)
    exact (h_smooth.comp contDiff_snd).sub
      (contDiff_fst.mul ((contDiff_const.add (contDiff_snd.pow 2)).inv (fun p => h_ne p.2)))
  have hφ_smooth : ContDiff ℝ ∞ φ := contDiff_const
  have hφ_mono : Monotone φ := monotone_const
  have hu_zero : ∀ x, u 0 x = 0 := fun x => by simp [u]
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (Real.arctan x) x := by
    intro x
    have d1 : HasDerivAt (fun y : ℝ => y * Real.arctan y)
        (1 * Real.arctan x + x * (1 / (1 + x ^ 2))) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_arctan x)
    have d2 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    have d3 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log (1 + y ^ 2))
        ((1 / 2 : ℝ) * (2 * x / (1 + x ^ 2))) x :=
      (d2.log (h_ne x)).const_mul (1 / 2 : ℝ)
    have d4 := d1.sub d3
    have hval : 1 * Real.arctan x + x * (1 / (1 + x ^ 2)) -
        (1 / 2 : ℝ) * (2 * x / (1 + x ^ 2)) = Real.arctan x := by
      have hx := h_ne x
      field_simp
      ring
    rwa [hval] at d4
  have hderiv_h : deriv h = Real.arctan := funext fun x => (hh_deriv x).deriv
  have hlap_u : ∀ t x : ℝ, (Δ (u t)) x = t * (1 + x ^ 2)⁻¹ := by
    intro t x
    have hsmul : u t = t • h := rfl
    have h2 : ContDiffAt ℝ 2 h x :=
      h_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
    rw [hsmul, InnerProductSpace.laplacian_smul t h2]
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_h]
    rw [(Real.hasDerivAt_arctan x).deriv]
    simp [smul_eq_mul, one_div]
  have hpde : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      HasDerivAt (fun s => u s x) (f t x + (Δ (u t)) x) t := by
    intro t _ x
    have hval : f t x + (Δ (u t)) x = 1 * h x := by
      rw [hlap_u t x]
      simp [f]
    rw [hval]
    exact (hasDerivAt_id t).mul_const (h x)
  have hint_eq : ∀ t x : ℝ, φ (f t x) * (-(Δ (u t)) x) = (-t) * (1 + x ^ 2)⁻¹ := by
    intro t x
    rw [hlap_u t x]
    simp [φ]
  have hint_space : ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x => φ (f t x) * (-(Δ (u t)) x)) (volume : Measure ℝ) := by
    intro t _
    have : (fun x => φ (f t x) * (-(Δ (u t)) x)) = fun x => (-t) * (1 + x ^ 2)⁻¹ :=
      funext (hint_eq t)
    rw [this]
    exact integrable_inv_one_add_sq.const_mul (-t)
  have hval_space : ∀ t : ℝ,
      (∫ x, φ (f t x) * (-(Δ (u t)) x) ∂(volume : Measure ℝ)) = (-Real.pi) * t := by
    intro t
    have : (fun x => φ (f t x) * (-(Δ (u t)) x)) = fun x => (-t) * (1 + x ^ 2)⁻¹ :=
      funext (hint_eq t)
    rw [this, integral_const_mul, integral_univ_inv_one_add_sq]
    ring
  have hint_time : IntervalIntegrable
      (fun t => ∫ x, φ (f t x) * (-(Δ (u t)) x) ∂(volume : Measure ℝ)) volume 0 1 := by
    have : (fun t => ∫ x, φ (f t x) * (-(Δ (u t)) x) ∂(volume : Measure ℝ)) =
        fun t => (-Real.pi) * t := funext hval_space
    rw [this]
    exact (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hres := H ℝ (volume : Measure ℝ) 1 u f φ zero_lt_one hu_smooth hf_smooth
    hφ_smooth hφ_mono hu_zero hpde hint_space hint_time
  have hfn : (fun t => ∫ x, φ (f t x) * (-(Δ (u t)) x) ∂(volume : Measure ℝ)) =
      fun t => (-Real.pi) * t := funext hval_space
  rw [hfn, intervalIntegral.integral_const_mul, integral_id] at hres
  norm_num at hres
  linarith [Real.pi_pos]
