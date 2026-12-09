import OMAStatements.S_mo_263095

open MeasureTheory Set FourierTransform Filter Topology
namespace OMA.S_mo_263095

lemma coePos (u : space) : positive u =ᵐ[volume] (Ioi (0:ℝ)).indicator u :=
  MemLp.coeFn_toLp _

noncomputable def negP (u : space) := u - positive u

lemma coeNeg (u : space) : negP u =ᵐ[volume] (Iic (0:ℝ)).indicator u := by
  filter_upwards [Lp.coeFn_sub u (positive u), coePos u] with x h₁ h₂
  rw [negP, h₁, Pi.sub_apply, h₂]
  by_cases hx : 0 < x
  · simp [hx, not_le.mpr hx]
  · simp [hx, le_of_not_gt hx]

lemma intSq (u : space) : Integrable (fun x : ℝ => ‖u x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)

lemma normSq (u : space) : ‖u‖ ^ 2 = ∫ x : ℝ, ‖u x‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [L2.inner_def] at h
  have hh : (∫ x : ℝ, inner ℂ (u x) (u x)) = ((∫ x : ℝ, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    change _ = Complex.ofRealCLM (∫ x : ℝ, ‖u x‖ ^ 2)
    rw [← Complex.ofRealCLM.integral_comp_comm (intSq u)]
    congr 1
    funext x
    change _ = Complex.ofReal (‖u x‖ ^ 2)
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u x)
  rw [hh] at h
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h.symm)

lemma splitAux (u : space) : ‖positive u‖ ^ 2 + ‖negP u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [normSq, ← integral_add (intSq (positive u)) (intSq (negP u))]
  apply integral_congr_ae
  filter_upwards [coePos u, coeNeg u] with x h₁ h₂
  rw [h₁, h₂]
  by_cases hx : 0 < x
  · simp [hx, not_le.mpr hx]
  · simp [hx, le_of_not_gt hx]

lemma posSub (u v : space) : positive (u-v) = positive u - positive v := by
  apply Lp.ext
  filter_upwards [coePos (u-v), coePos u, coePos v, Lp.coeFn_sub u v, Lp.coeFn_sub (positive u) (positive v)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₅,Pi.sub_apply,h₂,h₃]
  by_cases hx : 0 < x
  · simpa only [indicator_of_mem (mem_Ioi.mpr hx), Pi.sub_apply] using h₄
  · simp [hx]

lemma fullSub (u v : space) : full (u-v) = full u - full v := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  change F.symm (F (u-v) - (2:ℂ) • positive (F (u-v))) = _
  let A := F u - (2:ℂ) • positive (F u)
  let B := F v - (2:ℂ) • positive (F v)
  change _ = F.symm A - F.symm B
  rw [show F (u-v) = F u - F v from map_sub F u v, posSub, smul_sub, ← (map_sub F.symm A B)]
  apply congrArg (fun w : space => F.symm w)
  dsimp only [A,B]
  abel

lemma fullAux (u : space) : ‖full u‖ = ‖u‖ := by
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm (𝓕 u - (2:ℂ) • positive (𝓕 u))‖ = ‖u‖
  rw [LinearIsometryEquiv.norm_map, ← Lp.norm_fourier_eq u]
  generalize (𝓕 u : space) = v
  have he : ‖v - (2:ℂ) • positive v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [normSq, normSq v]
    apply integral_congr_ae
    filter_upwards [coePos v, Lp.coeFn_sub v ((2:ℂ) • positive v), Lp.coeFn_smul (2:ℂ) (positive v)] with x h₁ h₂ h₃
    rw [h₂, Pi.sub_apply, h₃, Pi.smul_apply, h₁]
    by_cases hx : 0 < x
    · simp only [mem_Ioi.mpr hx, indicator_of_mem, smul_eq_mul]
      rw [show v x - 2 * v x = -(v x) by ring, norm_neg]
    · simp [hx]
  nlinarith only [he, norm_nonneg (v - (2:ℂ) • positive v), norm_nonneg v]

lemma posIdem (u : space) : positive (positive u) = positive u := by
  apply Lp.ext
  filter_upwards [coePos u, coePos (positive u)] with x h₁ h₂
  by_cases hx : 0 < x
  · rw [h₂, indicator_of_mem (mem_Ioi.mpr hx)]
  · rw [h₂, indicator_of_notMem (mt mem_Ioi.mp hx), h₁, indicator_of_notMem (mt mem_Ioi.mp hx)]

lemma negativeBound (K : space →L[ℂ] space) (hK : represents K) (hn : ‖K‖ = 1)
    (u : space) (hu : full u = u) : ‖negP (K (positive u))‖ ≤ 2 * ‖negP u‖ := by
  set v := positive u
  have he : positive (K v) = positive (full v) := by
    apply Lp.ext
    filter_upwards [coePos (K v), coePos (full v), hK v] with x h₁ h₂ hx
    rw [h₁,h₂]
    by_cases h : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr h), indicator_of_mem (mem_Ioi.mpr h), hx.1 h]
      have hpos : positive v = v := posIdem u
      rw [hpos]
      have hz : (∫ y in Ioc (-x) 0, v y / ((x-y : ℝ) : ℂ)) = 0 := by
        calc
          _ = ∫ _ : ℝ in Ioc (-x) 0, (0:ℂ) := by
            apply setIntegral_congr_ae measurableSet_Ioc
            filter_upwards [coePos u] with y hy hy'
            change positive u y / _ = 0
            rw [hy, indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr hy'.2)), zero_div]
          _ = _ := integral_zero _ _
      rw [hz, mul_zero, add_zero]
    · simp [h]
  have hb := K.le_opNorm v
  rw [hn, one_mul] at hb
  have hs := splitAux (K v)
  rw [he] at hs
  have ht := splitAux (full v)
  rw [fullAux] at ht
  have hc : ‖negP (K v)‖ ≤ ‖negP (full v)‖ := by
    nlinarith [norm_nonneg (negP (K v)), norm_nonneg (negP (full v)), norm_nonneg (K v), norm_nonneg v]
  have hd : negP (full v) = negP u - negP (full (negP u)) := by
    have hh : full v = u - full (negP u) := by rw [negP, fullSub, hu, sub_sub_cancel]
    rw [hh, negP, posSub]
    change u - full (negP u) - (positive u - positive (full (negP u))) = (u - positive u) - (full (negP u) - positive (full (negP u)))
    abel
  have hle : ‖negP (full (negP u))‖ ≤ ‖negP u‖ := by
    have h := splitAux (full (negP u))
    rw [fullAux] at h
    nlinarith [sq_nonneg ‖positive (full (negP u))‖, norm_nonneg (negP (full (negP u))), norm_nonneg (negP u)]
  calc
    _ ≤ ‖negP (full v)‖ := hc
    _ ≤ ‖negP u‖ + ‖negP (full (negP u))‖ := hd ▸ norm_sub_le _ _
    _ ≤ _ := by linarith

noncomputable def bumpAux : ContDiffBump (-2:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def freqAux : SchwartzMap ℝ ℂ := by
  let b := bumpAux
  have h : HasCompactSupport (fun x : ℝ => (b x : ℂ)) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  exact h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)

lemma freqZero (x : ℝ) (hx : 0 < x) : freqAux x = 0 := by
  change (bumpAux x : ℂ) = 0
  rw [bumpAux.zero_of_le_dist]
  · simp
  · change 1 ≤ dist x (-2)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

lemma freqNe : freqAux ≠ 0 := by
  intro h
  have h' := DFunLike.congr_fun h (-2:ℝ)
  change (bumpAux (-2) : ℂ) = (0:ℂ) at h'
  rw [bumpAux.one_of_mem_closedBall (by simp [bumpAux])] at h'
  norm_num at h'

noncomputable def waveAux (f : SchwartzMap ℝ ℂ) (R : ℝ) : SchwartzMap ℝ ℂ := SchwartzMap.compSubConstCLM ℂ R f

lemma waveFourier (f : SchwartzMap ℝ ℂ) (hf : ∀ x > 0, (𝓕 f) x = 0) (R x : ℝ) (hx : 0 < x) : (𝓕 (waveAux f R)) x = 0 := by
  have hh : (waveAux f R : ℝ → ℂ) = (f : ℝ → ℂ) ∘ (fun v => v + -R) := by
    funext v
    simp [waveAux, sub_eq_add_neg]
  have he := congrFun (SchwartzMap.fourier_coe (waveAux f R)) x
  change (𝓕 (waveAux f R)) x = (𝓕 (waveAux f R : ℝ → ℂ)) x at he
  rw [he, hh]
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) ((f : ℝ → ℂ) ∘ (fun v => v + -R)) x = 0
  rw [VectorFourier.fourierIntegral_comp_add_right]
  have hv := congrFun (SchwartzMap.fourier_coe f) x
  change (𝓕 f) x = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (f : ℝ → ℂ) x at hv
  change (Real.fourierChar ((innerₗ ℝ) (-R) x)) • VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (f : ℝ → ℂ) x = (0:ℂ)
  rw [← hv, hf x hx, smul_zero]

set_option maxHeartbeats 1000000 in
lemma waveFixed (f : SchwartzMap ℝ ℂ) (hf : ∀ x > 0, (𝓕 f) x = 0) (R : ℝ) :
    full ((waveAux f R).toLp 2 volume) = (waveAux f R).toLp 2 volume := by
  have hz : positive (𝓕 ((waveAux f R).toLp 2 volume)) = 0 := by
    rw [SchwartzMap.toLp_fourier_eq]
    let g : SchwartzMap ℝ ℂ := 𝓕 (waveAux f R)
    let u : space := g.toLp 2 volume
    change positive u = 0
    apply Lp.ext
    filter_upwards [coePos u, g.coeFn_toLp 2 volume, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h₁ h₂ h₃
    rw [h₁, h₃]
    by_cases hx : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr hx)]
      change u x = g x at h₂
      rw [h₂]
      exact waveFourier f hf R x hx
    · simp [hx]
  rw [full, hz, smul_zero, sub_zero, fourierInv_fourier_eq]

lemma tailDom (f : SchwartzMap ℝ ℂ) : Integrable (fun t : ℝ => ‖t‖ ^ 4 * ‖f t‖ ^ 2) := by
  obtain ⟨C, _, h⟩ := f.decay 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  apply ((f.integrable_pow_mul volume 4).const_mul C).mono'
  · exact ((continuous_norm.pow 4).mul (f.continuous.norm.pow 2)).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_right (h t) (show 0 ≤ ‖f t‖ * ‖t‖ ^ 4 by positivity)
    nlinarith only [hh]

lemma tailSq (f : SchwartzMap ℝ ℂ) (R : ℝ) (hR : 0 < R) (u : space)
    (hu : u =ᵐ[volume] (Iic (0:ℝ)).indicator (fun x => f (x-R))) :
    ‖u‖ ^ 2 ≤ (∫ t : ℝ, ‖t‖ ^ 4 * ‖f t‖ ^ 2) / R ^ 4 := by
  have hh : (fun x : ℝ => ‖u x‖ ^ 2) =ᵐ[volume] fun x : ℝ => (Iic (0:ℝ)).indicator (fun x => ‖f (x-R)‖ ^ 2) x := by
    filter_upwards [hu] with x hx
    rw [hx]
    by_cases h : x ≤ 0 <;> simp [h]
  rw [normSq, integral_congr_ae hh, ← integral_add_right_eq_self _ R, ← integral_div]
  refine integral_mono ((Integrable.congr (intSq u) hh).comp_add_right R) ((tailDom f).div_const _) fun x => ?_
  by_cases h : x+R ≤ 0
  · rw [indicator_of_mem (mem_Iic.mpr h), add_sub_cancel_right, le_div_iff₀ (by positivity)]
    have hle : R ≤ ‖x‖ := by rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    rw [mul_comm (‖f x‖ ^ 2) (R^4)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hle 4) (sq_nonneg ‖f x‖)
  · rw [indicator_of_notMem (mt mem_Iic.mp h)]
    positivity

noncomputable def outputAux (K : space →L[ℂ] space) (u : space) (R : ℝ) : space :=
  Complex.ofReal R • Lp.compMeasurePreserving (fun s : ℝ => s-R)
    (by simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-R)) (negP (K (positive u)))

lemma outputNorm (K : space →L[ℂ] space) (u : space) (R : ℝ) (hR : 0 ≤ R) :
    ‖outputAux K u R‖ = R * ‖negP (K (positive u))‖ := by
  rw [outputAux, norm_smul, Lp.norm_compMeasurePreserving, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]

lemma outputLimit (K : space →L[ℂ] space) (u : ℕ → space) (C : ℝ)
    (hb : ∀ n, ‖negP (K (positive (u n)))‖ ≤ 2 * ‖negP (u n)‖)
    (ht : ∀ n : ℕ, 0 < n → ‖negP (u n)‖ ^ 2 ≤ C / (n:ℝ) ^ 4) :
    Tendsto (fun n : ℕ => outputAux K (u n) n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun n : ℕ => 4*C*((n:ℝ)⁻¹)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (hh.pow 2).const_mul (4*C)
  have hsq : Tendsto (fun n : ℕ => ‖outputAux K (u n) n‖ ^ 2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun n => sq_nonneg _
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      rw [outputNorm _ _ _ hn'.le]
      calc
        _ ≤ ((n:ℝ) * (2 * ‖negP (u n)‖)) ^ 2 := by gcongr; exact hb n
        _ = (4 * (n:ℝ)^2) * ‖negP (u n)‖ ^ 2 := by ring
        _ ≤ (4 * (n:ℝ)^2) * (C / (n:ℝ)^4) := by gcongr; exact ht n hn
        _ = _ := by field_simp
  convert (Real.continuous_sqrt.continuousAt.tendsto.comp hsq) using 1
  · funext n
    simp [Real.sqrt_sq (norm_nonneg _)]
  · simp

set_option maxHeartbeats 1000000 in
lemma outputRep (K : space →L[ℂ] space) (hK : represents K) (f : SchwartzMap ℝ ℂ) (u : space) (R : ℝ)
    (hu : u =ᵐ[volume] fun x => f (x-R)) :
    ∀ᵐ s : ℝ, s < R → outputAux K u R s =
      factor * ((R:ℂ) * (∫ y in Ioi (-(s-R)), f (y-R) / ((s-R-y:ℝ):ℂ))) := by
  let mp : MeasurePreserving (fun s : ℝ => s-R) volume volume := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-R)
  let w : space := Lp.compMeasurePreserving _ mp (negP (K (positive u)))
  change ∀ᵐ s : ℝ, s < R → (Complex.ofReal R • w : space) s = _
  have hr := mp.quasiMeasurePreserving.ae (hK (positive u))
  have hh := mp.quasiMeasurePreserving.ae (coeNeg (K (positive u)))
  have hw := Lp.coeFn_compMeasurePreserving (negP (K (positive u))) mp
  filter_upwards [hr, hh, hw, Lp.coeFn_smul (Complex.ofReal R) w] with s hr hh hw hs hsR
  have hneg : s-R < 0 := sub_neg.mpr hsR
  have hx : K (positive u) (s-R) = factor * ∫ y in Ioi (-(s-R)), positive u y / ((s-R-y:ℝ):ℂ) := hr.2 hneg
  change negP (K (positive u)) (s-R) = (Iic (0:ℝ)).indicator (K (positive u)) (s-R) at hh
  rw [hs, Pi.smul_apply, hw]
  change (Complex.ofReal R) * negP (K (positive u)) (s-R) = _
  rw [hh, indicator_of_mem (mem_Iic.mpr hneg.le), hx, mul_left_comm]
  congr 2
  apply setIntegral_congr_ae measurableSet_Ioi
  filter_upwards [coePos u, hu] with y hy hy' hys
  rw [hy, indicator_of_mem (mem_Ioi.mpr (show 0 < y by linarith [mem_Ioi.mp hys])), hy']

lemma normKernelLimit (f : SchwartzMap ℝ ℂ) (s : ℝ) :
    Tendsto (fun n : ℕ => ∫ t in Ioi (-s), f t / Complex.ofReal (-2 + (s-t)/(n:ℝ))) atTop
      (𝓝 ((∫ t in Ioi (-s), f t) / (-2:ℂ))) := by
  rw [← integral_div]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
  · exact Eventually.of_forall fun n => (f.continuous.measurable.div (by fun_prop)).aestronglyMeasurable
  · have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (2*s)] with n hn hn'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change -s < t at ht
    have hle : (s-t)/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    exact div_le_self (norm_nonneg _) (by linarith)
  · exact f.integrable.norm.integrableOn
  · filter_upwards with t
    have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hj := (hi.const_mul (s-t)).const_add (-2)
    have hk : Tendsto (fun n : ℕ => (-2 : ℝ) + (s-t)/(n:ℝ)) atTop (𝓝 (-2)) := by
      simpa [div_eq_mul_inv] using hj
    have hl : Tendsto (fun n : ℕ => Complex.ofReal (-2 + (s-t)/(n:ℝ))) atTop (𝓝 (-2)) := by
      simpa only [Function.comp_def, Complex.ofReal_neg, Complex.ofReal_ofNat] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hk)
    exact tendsto_const_nhds.div hl (by norm_num)

lemma translateKernel (f : ℝ → ℂ) (s R : ℝ) (hR : R ≠ 0) :
    (R:ℂ) * (∫ y in Ioi (-(s-R)), f (y-R) / ((s-R-y:ℝ):ℂ)) =
    ∫ t in Ioi (-s), f t / Complex.ofReal (-2 + (s-t)/R) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ R, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : -s < t
  · have hyt : t+R ∈ Ioi (-(s-R)) := by change -(s-R) < t+R; linarith
    rw [indicator_of_mem hyt, indicator_of_mem (show t ∈ Ioi (-s) from ht), add_sub_cancel_right]
    have he : Complex.ofReal (-2 + (s-t)/R) = ((s-R-(t+R):ℝ):ℂ) / (R:ℂ) := by
      rw [← Complex.ofReal_div]
      apply congrArg Complex.ofReal
      field_simp; ring
    rw [he, div_div_eq_mul_div]
    ring
  · have hyt : t+R ∉ Ioi (-(s-R)) := by change ¬ (-(s-R) < t+R); linarith
    rw [indicator_of_notMem hyt, indicator_of_notMem (mt mem_Ioi.mp ht), mul_zero]

lemma vanishingAux (f : SchwartzMap ℝ ℂ) (w : ℕ → space)
    (hlim : Tendsto w atTop (𝓝 0))
    (hrep : ∀ n : ℕ, ∀ᵐ s : ℝ, s < (n:ℝ) → w n s =
       factor * ((n:ℂ) * (∫ y in Ioi (-(s-(n:ℝ))), f (y-n) / ((s-(n:ℝ)-y:ℝ):ℂ)))) :
    ∀ᵐ x : ℝ, (∫ t in Ioi (-x), f t) = 0 := by
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have he := ae_all_iff.2 hrep
  filter_upwards [he, hsub, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with s hs hsub hz
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh : (fun n : ℕ => w n s) =ᶠ[atTop] (fun n : ℕ => factor * (∫ t in Ioi (-s), f t / Complex.ofReal (-2 + (s-t)/(n:ℝ)))) := by
    filter_upwards [ht.eventually_gt_atTop s, ht.eventually_gt_atTop 0] with n hn hn'
    rw [hs n hn]
    congr 1
    simpa only [Complex.ofReal_natCast] using translateKernel f s n hn'.ne'
  have ha := ((normKernelLimit f s).const_mul factor).congr' hh.symm
  have hb : factor * ((∫ t in Ioi (-s), f t) / (-2:ℂ)) = 0 := by
    change (0 : space) s = (0 : ℂ) at hz
    rw [← hz]
    exact tendsto_nhds_unique (ha.comp hns.tendsto_atTop) hsub
  have hne : factor ≠ 0 := by
    simp [factor, Real.pi_ne_zero]
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hb).resolve_left hne)).resolve_right (by norm_num)

lemma primitiveAux (f : SchwartzMap ℝ ℂ) (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, f t) + (∫ t in Ioi b, f t) = ∫ t in Ioi a, f t := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_union]
  · rw [show Ioc a b ∪ Ioi b = Ioi a by
      ext x
      simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · rintro (h|h)
        · exact h.1
        · exact hab.trans_lt h
      · intro h
        by_cases hx : x ≤ b
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr (lt_of_not_ge hx)]
  · exact disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx.2 hy).elim
  · exact measurableSet_Ioi
  · exact f.integrable.integrableOn
  · exact f.integrable.integrableOn

lemma primFun (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    (∫ t in (0:ℝ)..x, f t) = (∫ t in Ioi (0:ℝ), f t) - (∫ t in Ioi x, f t) := by
  by_cases h : 0 ≤ x
  · exact eq_sub_of_add_eq (primitiveAux f 0 x h)
  · rw [intervalIntegral.integral_symm (a := x) (b := 0) (f := (f : ℝ → ℂ))]
    have hh := primitiveAux f x 0 (le_of_not_ge h)
    rw [← hh]
    abel

lemma primZero (f : SchwartzMap ℝ ℂ) (h : ∀ᵐ x : ℝ, (∫ t in Ioi (-x), f t) = 0) : f = 0 := by
  have hf : Continuous (fun x : ℝ => ∫ t in Ioi x, f t) := by
    have he : (fun x : ℝ => ∫ t in Ioi x, f t) = fun x : ℝ => (∫ t in Ioi (0:ℝ), f t) - ∫ t in (0:ℝ)..x, f t := by
      funext x
      rw [primFun]
      abel
    rw [he]
    exact continuous_const.sub (intervalIntegral.differentiable_integral_of_continuous f.continuous).continuous
  have hz (x : ℝ) : (∫ t in Ioi (-x), f t) = 0 := by
    by_contra hx
    have ho : IsOpen {x : ℝ | (∫ t in Ioi (-x), f t) ≠ 0} := (isClosed_singleton.preimage (hf.comp continuous_neg)).isOpen_compl
    have hm : (volume : Measure ℝ) {x : ℝ | (∫ t in Ioi (-x), f t) ≠ 0} = 0 := by simpa only [ae_iff] using h
    exact (ho.measure_ne_zero volume ⟨x, hx⟩) hm
  have hzero (x : ℝ) : (∫ t in Ioi x, f t) = 0 := by simpa using hz (-x)
  have hi : (fun x : ℝ => ∫ t in (0:ℝ)..x, f t) = fun _ => (0:ℂ) := by
    funext x
    rw [primFun, hzero, hzero, sub_zero]
  ext x
  have hd := intervalIntegral.integral_hasDerivAt_right (f.continuous.intervalIntegrable 0 x)
    f.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter f.continuous.continuousAt
  change HasDerivAt (fun u : ℝ => ∫ t in (0:ℝ)..u, f t) (f x) x at hd
  rw [hi] at hd
  simpa using hd.deriv.symm

end OMA.S_mo_263095

open OMA.S_mo_263095

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263095.main) := by
  rintro ⟨K, hK, hn⟩
  let f : SchwartzMap ℝ ℂ := 𝓕⁻ freqAux
  have hf : 𝓕 f = freqAux := fourier_fourierInv_eq freqAux
  let u : ℕ → space := fun n => (waveAux f n).toLp 2 volume
  have hu (n : ℕ) : u n =ᵐ[volume] fun x => f (x-(n:ℝ)) := by
    filter_upwards [(waveAux f (n:ℝ)).coeFn_toLp 2 volume] with x hx
    change (waveAux f (n:ℝ)).toLp 2 volume x = _
    rw [hx]
    exact SchwartzMap.compSubConstCLM_apply f (n:ℝ) x
  have hfix (n : ℕ) : full (u n) = u n := waveFixed f (by rw [hf]; exact freqZero) n
  have ht (n : ℕ) (hn' : 0 < n) : ‖negP (u n)‖ ^ 2 ≤ (∫ t : ℝ, ‖t‖ ^ 4 * ‖f t‖ ^ 2) / (n:ℝ)^4 := by
    refine tailSq f n (by exact_mod_cast hn') _ ?_
    filter_upwards [coeNeg (u n), hu n] with x hx hx'
    rw [hx]
    by_cases h : x ≤ 0 <;> simp [h, hx']
  have hl := outputLimit K u _ (fun n => negativeBound K hK hn (u n) (hfix n)) ht
  have hz := vanishingAux f (fun n : ℕ => outputAux K (u n) n) hl (fun n => by
    simpa only [Complex.ofReal_natCast] using outputRep K hK f (u n) n (hu n))
  have hzero := primZero f hz
  apply freqNe
  rw [← hf, hzero, FourierTransform.fourier_zero]
