import OMAStatements.S_mo_343857
import Mathlib

-- Problem: mo-343857 (statement written in this run, statements/mo-343857.lean)
-- Credit: @julianibarz

open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_343857.main := by
  intro α β t hα hβ ht ht1
  have hsum : 0 < α + β := add_pos hα hβ
  have ht0 : 0 < t := (div_pos hα hsum).trans_le ht
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let f : ℝ → ℝ := fun x => x ^ (α - 1) * (1 - x) ^ (β - 1)
  let p := α / t
  let q := β / (1 - t)
  have hp : 0 < p := div_pos hα ht0
  have hq : 0 < q := div_pos hβ h1t
  have hpq : p ≤ q := by
    have h := (div_le_iff₀ hsum).mp ht
    apply (div_le_div_iff₀ ht0 h1t).mpr
    linarith
  let d : ℝ → ℝ := fun x => p * x + q * (1 - x)
  let g : ℝ → ℝ := fun x => p * x / d x
  let j : ℝ → ℝ := fun x => p * q / d x ^ (2 : ℕ)
  let k := (p / (α + β)) ^ α * (q / (α + β)) ^ β
  let b := ((α + β) * t / α) ^ α * ((α + β) * (1 - t) / β) ^ β
  have hleft : 0 ≤ (α + β) * t / α := by positivity
  have hright : 0 ≤ (α + β) * (1 - t) / β := by positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hkb : b * k = 1 := by
    have h₁ : (α + β) * t / α * (p / (α + β)) = 1 := by
      dsimp [p]
      field_simp [hα.ne', hsum.ne', ht0.ne']
    have h₂ : (α + β) * (1 - t) / β * (q / (α + β)) = 1 := by
      dsimp [q]
      field_simp [hβ.ne', hsum.ne', h1t.ne']
    dsimp only [b, k]
    rw [mul_mul_mul_comm, ← Real.mul_rpow hleft (div_nonneg hp.le hsum.le),
      ← Real.mul_rpow hright (div_nonneg hq.le hsum.le), h₁, h₂]
    simp
  change (∫ x in t..1, f x) / (∫ x in (0 : ℝ)..1, f x) ≤ b
  rw [intervalIntegral.integral_of_le ht1.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x := by
    intro x hx
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
  have hf_ae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    exact hf0 x hx
  by_cases htotal : (∫ x in Ioo (0 : ℝ) 1, f x) = 0
  · simpa [htotal] using hb
  have htotal_pos : 0 < ∫ x in Ioo (0 : ℝ) 1, f x :=
    lt_of_le_of_ne (integral_nonneg_of_ae hf_ae) (Ne.symm htotal)
  have hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    by_contra hn
    exact htotal (integral_undef hn)
  have hsub : Ioo t 1 ⊆ Ioo (0 : ℝ) 1 := fun _ hx => ⟨ht0.trans hx.1, hx.2⟩
  have hdpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < d x := by
    intro x hx
    have hx0 := hx.1
    have hx1 := sub_pos.mpr hx.2
    dsimp [d]
    positivity
  have hdt : d t = α + β := by
    dsimp [d, p, q]
    field_simp [ht0.ne', h1t.ne']
  have hderiv : ∀ x ∈ Ioo t 1, HasDerivWithinAt g (j x) (Ioo t 1) x := by
    intro x hx
    have hd : d x ≠ 0 := (hdpos x (hsub hx)).ne'
    have hpx := (hasDerivAt_id x).const_mul p
    have hqx := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul q)
    have h : HasDerivAt g
        ((p * 1 * d x - p * x * (p * 1 + q * (0 - 1))) / d x ^ (2 : ℕ)) x :=
      hpx.div (hpx.add hqx) hd
    have hnum : p * 1 * d x - p * x * (p * 1 + q * (0 - 1)) = p * q := by
      dsimp [d]
      ring
    rw [hnum] at h
    exact h.hasDerivWithinAt
  have hinj : InjOn g (Ioo t 1) := by
    intro x hx y hy hxy
    have hd₁ := (hdpos x (hsub hx)).ne'
    have hd₂ := (hdpos y (hsub hy)).ne'
    change p * x / d x = p * y / d y at hxy
    have h := (div_eq_div_iff hd₁ hd₂).mp hxy
    have he : (p * q) * (x - y) = 0 := by
      dsimp [d] at h
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hp.ne' hq.ne'))
  have himage : g '' Ioo t 1 ⊆ Ioo (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 := ht0.trans hx.1
    have hd := hdpos x (hsub hx)
    change 0 < p * x / d x ∧ p * x / d x < 1
    refine ⟨by positivity, (div_lt_one hd).mpr ?_⟩
    exact lt_add_of_pos_right _ (mul_pos hq (sub_pos.mpr hx.2))
  have hpoint : ∀ x ∈ Ioo t 1, k * f x ≤ |j x| • f (g x) := by
    intro x hx
    have hx0 := ht0.trans hx.1
    have hx1 := sub_pos.mpr hx.2
    have hd := hdpos x (hsub hx)
    have hp' : 0 < p / d x := div_pos hp hd
    have hq' : 0 < q / d x := div_pos hq hd
    have hds : d x ≤ α + β := by
      rw [← hdt]
      dsimp [d]
      nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hx.1.le)]
    have hg : g x = x * (p / d x) := by dsimp [g]; ring
    have hg' : 1 - g x = (1 - x) * (q / d x) := by
      dsimp [g]
      field_simp [hd.ne']
      dsimp [d]
      ring
    have hj : j x = (p / d x) * (q / d x) := by
      rw [div_mul_div_comm, ← pow_two]
    have hpr : p / (α + β) ≤ p / d x :=
      div_le_div_of_nonneg_left hp.le hd hds
    have hqr : q / (α + β) ≤ q / d x :=
      div_le_div_of_nonneg_left hq.le hd hds
    calc
      k * f x ≤ ((p / d x) ^ α * (q / d x) ^ β) * f x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.rpow_le_rpow (by positivity) hpr hα.le)
            (Real.rpow_le_rpow (by positivity) hqr hβ.le) (by positivity)
            (by positivity)) (hf0 x (hsub hx))
      _ = |j x| • f (g x) := by
        have hpadd : (p / d x) ^ α = (p / d x) ^ (α - 1) * (p / d x) := by
          calc
            _ = (p / d x) ^ (α - 1) * (p / d x) ^ (1 : ℝ) := by
              rw [← Real.rpow_add hp', sub_add_cancel]
            _ = _ := by rw [Real.rpow_one]
        have hqadd : (q / d x) ^ β = (q / d x) ^ (β - 1) * (q / d x) := by
          calc
            _ = (q / d x) ^ (β - 1) * (q / d x) ^ (1 : ℝ) := by
              rw [← Real.rpow_add hq', sub_add_cancel]
            _ = _ := by rw [Real.rpow_one]
        simp only [smul_eq_mul, f]
        rw [hg', hg, hj, abs_of_pos (mul_pos hp' hq'),
          Real.mul_rpow hx0.le hp'.le, Real.mul_rpow hx1.le hq'.le, hpadd, hqadd]
        ring
  have hg_int := hf_int.mono_set himage
  have hj_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hderiv hinj f).mp hg_int
  have hbound : k * (∫ x in Ioo t 1, f x) ≤ ∫ x in Ioo (0 : ℝ) 1, f x := by
    rw [← integral_const_mul]
    calc
      (∫ x in Ioo t 1, k * f x) ≤ ∫ x in Ioo t 1, |j x| • f (g x) :=
        setIntegral_mono_on ((hf_int.mono_set hsub).const_mul k) hj_int measurableSet_Ioo hpoint
      _ = ∫ x in g '' Ioo t 1, f x :=
        (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj f).symm
      _ ≤ ∫ x in Ioo (0 : ℝ) 1, f x :=
        setIntegral_mono_set hf_int hf_ae (Eventually.of_forall himage)
  apply (div_le_iff₀ htotal_pos).mpr
  calc
    (∫ x in Ioo t 1, f x) = b * (k * ∫ x in Ioo t 1, f x) := by
      rw [← mul_assoc, hkb, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hb
