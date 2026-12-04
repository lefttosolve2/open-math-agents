import OMAStatements.S_mo_344237
open OMA.S_mo_344237
open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

lemma mo_344237_norm (t : ℝ) (ht : 0 < t) : ‖(t : ℂ) ^ Complex.I‖ = 1 := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.norm_exp]
  simp [Complex.mul_re, Complex.log_im, Complex.arg_ofReal_of_nonneg ht.le]

lemma mo_344237_linear (f : ℝ → ℂ)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f t / (t : ℂ)) t) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1, f t = (t : ℂ) * c := by
  let g : ℝ → ℂ := fun t => t⁻¹ • f t
  have hg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt g 0 t := by
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have hd := ((hasDerivAt_id t).inv ht0).smul (h t ht)
    change HasDerivAt g (t⁻¹ • (f t / (t : ℂ)) + (-1 / t ^ 2 : ℝ) • f t) t at hd
    have he : t⁻¹ • (f t / (t : ℂ)) + (-1 / t ^ 2 : ℝ) • f t = 0 := by
      simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow]
      field_simp
      ring
    rwa [he] at hd
  refine ⟨g (1 / 2), ?_⟩
  intro t ht
  have hb : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hh : ‖g t - g (1 / 2)‖ ≤ 0 * ‖t - 1 / 2‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hg z hz).differentiableAt)
      (fun z hz => by rw [(hg z hz).deriv, norm_zero])
      (convex_Ioo 0 1) hb ht
  have he : g t = g (1 / 2) := sub_eq_zero.mp (norm_eq_zero.mp (by
    simpa using hh))
  rw [← he]
  change f t = (t : ℂ) * (t⁻¹ • f t)
  rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)), one_mul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344237.main) := by
  intro H
  let A : M 1 := fun _ _ => -Complex.I
  let v : Module.Basis (Fin 1) ℂ (V 1) := Pi.basisFun ℂ (Fin 1)
  have hA : A.conjTranspose = -A := by
    ext i j
    change star (-Complex.I) = -(-Complex.I)
    simp [Complex.conj_I]
  have hev (j : Fin 1) : A.mulVec (v j) = (-Complex.I) • v j := by
    ext i
    simp [A, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Subsingleton.elim i (0 : Fin 1)]
  obtain ⟨x, _, hx, hlim⟩ := H 1 1 zero_lt_one A (fun _ => 0) hA
    (by simp) analyticOnNhd_const (fun _ => -Complex.I) v
    (fun _ _ _ => Subsingleton.elim _ _) hev
  let f : ℝ → ℂ := fun t => x 0 t 0
  have hf (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt f (f t / (t : ℂ)) t := by
    have hd := (hasDerivAt_pi.mp (hx 0 t ht)) 0
    have he : (Complex.I / (t : ℂ)) * (-Complex.I * f t) = f t / (t : ℂ) := by
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have he' : -(Complex.I / (t : ℂ) * (Complex.I * f t)) = f t / (t : ℂ) := by
      simpa only [neg_mul, mul_neg] using he
    have hd' : HasDerivAt f (-(Complex.I / (t : ℂ) * (Complex.I * f t))) t := by
      simpa [f, A, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hd
    rwa [he'] at hd'
  obtain ⟨c, hc⟩ := mo_344237_linear f hf
  let y : ℝ → ℂ := fun t => (t : ℂ) ^ Complex.I * f t
  have h₁ : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hh := (tendsto_pi_nhds.mp (hlim 0)) 0
    simpa [y, f, v, Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul] using hh
  have h₀ : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun t : ℝ => t * ‖c‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ht.mul_const ‖c‖
    refine hp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    simp [y, hc t ht, mo_344237_norm t ht.1, abs_of_pos ht.1]
  exact one_ne_zero (tendsto_nhds_unique h₁ h₀)
