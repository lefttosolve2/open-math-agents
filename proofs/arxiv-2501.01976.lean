import OMAStatements.S_arxiv_2501_01976

open MeasureTheory Set
open OMA.S_arxiv_2501_01976

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα _ hγ
  let affine : ℝ → ℝ := fun t => 1 + t / γ
  let g : ℝ → ℝ := fun u => α * u ^ (-(1 + α))
  have affine_pos (t : ℝ) (ht : 0 < t) : 0 < affine t := by
    dsimp [affine]
    positivity
  have affine_deriv (t : ℝ) : HasDerivAt affine γ⁻¹ t := by
    simpa only [id_eq, one_div] using (((hasDerivAt_id t).div_const γ).const_add 1)
  have density_eq : EqOn (fun t => |γ⁻¹| • g (affine t)) (density α γ) (Ioi 0) := by
    intro t ht
    change |γ⁻¹| * (α * affine t ^ (-(1 + α))) = (α / γ) / affine t ^ (1 + α)
    rw [abs_of_pos (inv_pos.mpr hγ), Real.rpow_neg (affine_pos t ht).le]
    ring
  have affine_mono : StrictMono affine := fun _ _ hxy =>
    add_lt_add_right ((div_lt_div_iff_of_pos_right hγ).mpr hxy) 1
  have affine_inj : InjOn affine (Ioi 0) := affine_mono.injective.injOn
  have affine_image : affine '' Ioi 0 = Ioi 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 1 < 1 + t / γ
      linarith [div_pos (mem_Ioi.mp ht) hγ]
    · intro hu
      refine ⟨(u - 1) * γ, mul_pos (sub_pos.mpr (mem_Ioi.mp hu)) hγ, ?_⟩
      change 1 + (u - 1) * γ / γ = u
      rw [mul_div_cancel_right₀ _ hγ.ne']
      ring
  have affine_deriv_within (t : ℝ) (_ : t ∈ Ioi 0) :
      HasDerivWithinAt affine γ⁻¹ (Ioi 0) t := (affine_deriv t).hasDerivWithinAt
  have hexp : -(1 + α) < -1 := by linarith
  refine ⟨by simp [cumulative], ?_, ?_, ?_⟩
  · intro t ht
    have h := ((affine_deriv t).rpow_const (p := -α) (Or.inl (affine_pos t ht).ne')).const_sub 1
    have hval : -(γ⁻¹ * -α * affine t ^ (-α - 1)) = density α γ t := by
      rw [show -α - 1 = -(1 + α) by ring, ← density_eq (mem_Ioi.mpr ht)]
      change _ = |γ⁻¹| * (α * affine t ^ (-(1 + α)))
      rw [abs_of_pos (inv_pos.mpr hγ)]
      ring
    rw [hval] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with x hx
    change 1 - 1 / affine x ^ α = 1 - affine x ^ (-α)
    rw [Real.rpow_neg (affine_pos x hx).le, one_div]
  · have hg : IntegrableOn g (affine '' Ioi 0) := by
      rw [affine_image]
      exact (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul α
    exact ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      affine_deriv_within affine_inj g).mp hg).congr_fun density_eq measurableSet_Ioi
  · calc
      (∫ t in Ioi (0 : ℝ), density α γ t) = ∫ t in Ioi (0 : ℝ), |γ⁻¹| • g (affine t) :=
        setIntegral_congr_fun measurableSet_Ioi fun _ ht => (density_eq ht).symm
      _ = ∫ u in Ioi (1 : ℝ), g u := by
        rw [← affine_image]
        exact (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          affine_deriv_within affine_inj g).symm
      _ = 1 := by
        simp only [g, integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one,
          show -(1 + α) + 1 = -α by ring, Real.one_rpow, neg_div_neg_eq]
        field_simp
