import OMAStatements.S_mo_253676

open OMA.S_mo_253676 MeasureTheory UnitAddTorus Filter Set
open scoped ComplexConjugate Pointwise

namespace QuarticFourier

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

private theorem coeff_congr {f g : UnitAddTorus d → ℂ} (h : f =ᵐ[volume] g) (k : d → ℤ) :
    mFourierCoeff f k = mFourierCoeff g k := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

private theorem parseval_pair {f g : UnitAddTorus d → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    HasSum (fun k => conj (mFourierCoeff f k) * mFourierCoeff g k)
      (∫ t, conj (f t) * g t) := by
  have h := hasSum_prod_mFourierCoeff (hf.toLp f) (hg.toLp g)
  have he : (∫ t, conj (hf.toLp f t) * hg.toLp g t) = ∫ t, conj (f t) * g t := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt
    rw [hft, hgt]
  rw [he] at h
  simpa only [coeff_congr hf.coeFn_toLp, coeff_congr hg.coeFn_toLp] using h

private theorem parseval_norm {f : UnitAddTorus d → ℂ} (hf : MemLp f 2 volume) :
    HasSum (fun k => ‖mFourierCoeff f k‖ ^ 2) (∫ t, ‖f t‖ ^ 2) := by
  have h := hasSum_sq_mFourierCoeff (hf.toLp f)
  have he : (∫ t, ‖hf.toLp f t‖ ^ 2) = ∫ t, ‖f t‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
  rw [he] at h
  simpa only [coeff_congr hf.coeFn_toLp] using h

private theorem norm_char (k : d → ℤ) (t : UnitAddTorus d) : ‖mFourier k t‖ = 1 := by
  simp [mFourier, norm_prod, fourier_apply, Circle.norm_coe]

private noncomputable def twist (f : UnitAddTorus d → ℂ) (k : d → ℤ) (t : UnitAddTorus d) :=
  mFourier k t * conj (f t)

private theorem twist_L2 {f : UnitAddTorus d → ℂ} (hf : MemLp f 2 volume) (k : d → ℤ) :
    MemLp (twist f k) 2 volume := by
  apply hf.congr_norm
  · exact (mFourier k).continuous.aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  · exact Eventually.of_forall (fun t => by simp [twist, norm_char])

private theorem twist_coeff (f : UnitAddTorus d → ℂ) (k j : d → ℤ) :
    conj (mFourierCoeff (twist f k) j) = mFourierCoeff f (k - j) := by
  simp only [mFourierCoeff, ← integral_conj, smul_eq_mul, twist]
  apply integral_congr_ae
  filter_upwards with t
  simp only [map_mul, Complex.conj_conj, ← mFourier_neg, ← mul_assoc, ← mFourier_add]
  congr 2
  abel_nf

private theorem twist_integrand (f g : UnitAddTorus d → ℂ) (k : d → ℤ) :
    (∫ t, conj (twist f k t) * g t) = mFourierCoeff (fun t => f t * g t) k := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul, twist, map_mul, Complex.conj_conj, ← mFourier_neg, mul_assoc]

theorem convolution_coeff {f g : UnitAddTorus d → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (k : d → ℤ) :
    Summable (fun j => ‖mFourierCoeff f (k-j) * mFourierCoeff g j‖) ∧
    HasSum (fun j => mFourierCoeff f (k-j) * mFourierCoeff g j)
      (mFourierCoeff (fun t => f t * g t) k) := by
  have hw := twist_L2 hf k
  have he : ∀ j, ‖mFourierCoeff f (k - j)‖ = ‖mFourierCoeff (twist f k) j‖ := by
    intro j
    rw [← twist_coeff, RCLike.norm_conj]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (((parseval_norm hw).summable.add (parseval_norm hg).summable).mul_left (1/2 : ℝ))
    intro j
    simp only [norm_mul, he]
    nlinarith only [sq_nonneg (‖mFourierCoeff (twist f k) j‖ - ‖mFourierCoeff g j‖)]
  · simpa only [twist_coeff, twist_integrand] using parseval_pair hw hg

theorem quartic {f : UnitAddTorus d → ℂ} (hf : MemLp f ⊤ volume) :
    HasSum (fun k : d → ℤ => ‖∑' j : d → ℤ,
      mFourierCoeff f (k-j) * mFourierCoeff f j‖ ^ 2) (∫ t, ‖f t‖ ^ 4) := by
  have hf2 : MemLp f 2 volume := hf.mono_exponent le_top
  have hf_sq : MemLp (fun t => f t * f t) ⊤ volume := hf.mul hf
  have hs := parseval_norm (hf_sq.mono_exponent (p := 2) le_top)
  have hterm (k : d → ℤ) := (convolution_coeff hf2 hf2 k).2.tsum_eq
  have hnorm : (∫ t, ‖f t * f t‖ ^ 2) = ∫ t, ‖f t‖ ^ 4 := by
    apply integral_congr_ae
    filter_upwards with t
    rw [norm_mul]
    ring
  rw [hnorm] at hs
  simpa only [hterm] using hs

private theorem pullback_cube {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    (∫ t, ‖f t‖ ^ 4) = ((2 * Real.pi) ^ n)⁻¹ * (∫ x in cube (Fin n), ‖onCube f x‖ ^ 4) := by
  let R : ℝ := 2 * Real.pi
  have hR : 0 < R := by unfold R; positivity
  let S : Set (Fin n → ℝ) := univ.pi (fun _ => Ioc 0 1)
  let T : Set (Fin n → ℝ) := univ.pi (fun _ => Ioc 0 R)
  let F : (Fin n → ℝ) → ℝ := fun x => ‖onCube f x‖ ^ 4
  have hST : R • S = T := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    change (∀ i ∈ (univ : Set (Fin n)), R⁻¹ * x i ∈ Ioc (0 : ℝ) 1) ↔
      ∀ i ∈ (univ : Set (Fin n)), x i ∈ Ioc (0 : ℝ) R
    simp_rw [← div_eq_inv_mul, mem_Ioc, div_pos_iff_of_pos_right hR, div_le_iff₀ hR, one_mul]
  have hTC : T =ᵐ[volume] cube (Fin n) :=
    (Measure.pi_Ioc_ae_eq_pi_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (s := univ) (f := 0) (g := fun _ => R)).trans
      (Measure.pi_Ico_ae_eq_pi_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
        (s := univ) (f := 0) (g := fun _ => R)).symm
  have hF (x : Fin n → ℝ) : F (R • x) = ‖f (fun i => (x i : UnitAddCircle))‖ ^ 4 := by
    unfold F onCube
    have he : (fun i => (((R • x) i / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        fun i => (x i : UnitAddCircle) := by
      funext i
      congr 1
      change (R * x i) / R = x i
      field_simp [hR.ne']
    rw [he]
  have hchange := Measure.setIntegral_comp_smul_of_pos
    (volume : Measure (Fin n → ℝ)) F S hR
  rw [hST, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    smul_eq_mul, setIntegral_congr_set hTC] at hchange
  rw [UnitAddTorus.integral_preimage (fun t => ‖f t‖ ^ 4) 0]
  simp_rw [hF] at hchange
  have hS : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} = S := by
    ext x
    simp [S]
  simp only [Pi.zero_apply, zero_add]
  rw [hS]
  exact hchange

private theorem cosMode_real (t : UnitAddCircle) : (cosMode t).im = 0 := by
  have h : conj (cosMode t) = cosMode t := by
    simp only [cosMode, ContinuousMap.coe_smul, ContinuousMap.add_apply, Pi.smul_apply,
      smul_eq_mul, map_mul, map_add, ← fourier_neg, neg_neg]
    have hc : conj (1 / 2 : ℂ) = 1 / 2 := by
      have h2 : conj (2 : ℂ) = 2 := by
        simpa only [Nat.cast_ofNat] using map_natCast (starRingEnd ℂ) 2
      simp [div_eq_mul_inv, h2]
    rw [hc, add_comm]
  have hh := congrArg Complex.im h
  rw [Complex.conj_im] at hh
  linarith

private theorem cosMode_coeff (j : ℤ) :
    fourierCoeff cosMode j = (1 / 2 : ℂ) * ((if j = 1 then 1 else 0) + (if j = -1 then 1 else 0)) := by
  change fourierCoeff ((1 / 2 : ℂ) • ((fourier 1 : UnitAddCircle → ℂ) + (fourier (-1) : UnitAddCircle → ℂ))) j = _
  have h1 : Integrable (fourier 1 : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
    (fourier 1).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fourier (-1) : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
    (fourier (-1)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [fourierCoeff.const_smul, fourierCoeff.add h1 h2, fourierCoeff_fourier, Pi.add_apply,
    Pi.single_apply, smul_eq_mul]


private theorem cosMode_coeff_real (j : ℤ) : (fourierCoeff cosMode j).im = 0 := by
  rw [cosMode_coeff]
  by_cases h₁ : j = 1 <;> by_cases h₂ : j = -1 <;> simp [h₁, h₂]

private theorem cosMode_even (j : ℤ) : fourierCoeff cosMode (2*j) = 0 := by
  rw [cosMode_coeff]
  have h₁ : 2*j ≠ 1 := by omega
  have h₂ : 2*j ≠ -1 := by omega
  simp [h₁, h₂]

private theorem cosMode_pos : 0 < ∫ t : UnitAddCircle, ‖cosMode t‖ ^ 4 ∂AddCircle.haarAddCircle := by
  have hc : Continuous (fun t => ‖cosMode t‖ ^ 4) := cosMode.continuous.norm.pow 4
  have hz : cosMode 0 = 1 := by
    simp [cosMode, smul_eq_mul, ← two_mul]
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun t => by positivity) (x := 0) (by rw [hz]; simp)

theorem proved : type_of% @OMA.S_mo_253676.main := by
  constructor
  · intro n f hf
    have hf' : MemLp f ⊤ volume := hf
    have hf2 : MemLp f 2 volume := hf'.mono_exponent le_top
    refine ⟨fun k => (convolution_coeff hf2 hf2 k).1, ?_⟩
    rw [← pullback_cube]
    exact quartic hf'
  · exact ⟨memLp_top_of_bound cosMode.continuous.aestronglyMeasurable ‖cosMode‖
      (Eventually.of_forall cosMode.norm_coe_le_norm), cosMode_real, cosMode_coeff_real,
      cosMode_even, cosMode_pos⟩


end QuarticFourier

theorem OMA.solution : type_of% @OMA.S_mo_253676.main := QuarticFourier.proved
