import OMAReductions.R_arxiv_2409_19103_R1_H1_R1_H1_R1

noncomputable section

namespace GronwallArea

open Set Function Metric Bornology Filter MeasureTheory Complex
open scoped Topology Real

lemma real_det_smulRight (c : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h0 : Complex.basisOneI 0 = 1 := by simp [Complex.coe_basisOneI]
  have h1 : Complex.basisOneI 1 = Complex.I := by simp [Complex.coe_basisOneI]
  have hrepr : ∀ v : ℂ, (Complex.basisOneI.repr v) 0 = v.re ∧ (Complex.basisOneI.repr v) 1 = v.im := by
    intro v
    have hv : v = v.re • Complex.basisOneI 0 + v.im • Complex.basisOneI 1 := by
      simp [h0, h1, Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hv]
    simp
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI]
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply]
  have hmap : ∀ x : ℂ, (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).toLinearMap) x = x * c :=
    fun _ => rfl
  rw [hmap, hmap, h0, h1, one_mul, (hrepr c).1, (hrepr c).2, (hrepr (Complex.I * c)).1, (hrepr (Complex.I * c)).2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The real-linear map `z ↦ z + c * conj z`. -/
def Lmap (c : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := z + c * (starRingEnd ℂ) z
  map_add' x y := by simp only [map_add]; ring
  map_smul' t z := by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply]; ring

lemma Lmap_apply (c z : ℂ) : Lmap c z = z + c * (starRingEnd ℂ) z := rfl

lemma det_Lmap (c : ℂ) : LinearMap.det (Lmap c) = 1 - ‖c‖ ^ 2 := by
  have h0 : Complex.basisOneI 0 = 1 := by simp [Complex.coe_basisOneI]
  have h1 : Complex.basisOneI 1 = Complex.I := by simp [Complex.coe_basisOneI]
  have hrepr : ∀ v : ℂ, (Complex.basisOneI.repr v) 0 = v.re ∧ (Complex.basisOneI.repr v) 1 = v.im := by
    intro v
    have hv : v = v.re • Complex.basisOneI 0 + v.im • Complex.basisOneI 1 := by
      simp [h0, h1, Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hv]
    simp
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, h0, h1, Lmap_apply, (hrepr _).1, (hrepr _).2]
  simp only [map_one, Complex.conj_I, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma norm_Lmap_ge (c z : ℂ) : (1 - ‖c‖) * ‖z‖ ≤ ‖Lmap c z‖ := by
  rw [Lmap_apply]
  have h1 : ‖c * (starRingEnd ℂ) z‖ = ‖c‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]
  have h2 := norm_sub_norm_le z (-(c * (starRingEnd ℂ) z))
  rw [sub_neg_eq_add, norm_neg, h1] at h2
  nlinarith

lemma norm_Lmap_le (c z : ℂ) : ‖Lmap c z‖ ≤ (1 + ‖c‖) * ‖z‖ := by
  rw [Lmap_apply]
  have h1 : ‖c * (starRingEnd ℂ) z‖ = ‖c‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]
  have h2 := norm_add_le z (c * (starRingEnd ℂ) z)
  rw [h1] at h2
  nlinarith

lemma Lmap_injective {c : ℂ} (hc : ‖c‖ < 1) : Injective (Lmap c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have h := norm_Lmap_ge c z
  rw [hz, norm_zero] at h
  have : ‖z‖ ≤ 0 := by nlinarith [norm_nonneg z]
  exact norm_le_zero_iff.mp this

lemma Lmap_bijective {c : ℂ} (hc : ‖c‖ < 1) : Bijective (Lmap c) :=
  ⟨Lmap_injective hc, LinearMap.injective_iff_surjective.mp (Lmap_injective hc)⟩

lemma Lmap_preimage_small {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) (e : ℂ) :
    ∃ y, Lmap c y = e ∧ ‖y‖ ≤ 2 * ‖e‖ := by
  obtain ⟨y, hy⟩ := (Lmap_bijective (by linarith)).2 e
  refine ⟨y, hy, ?_⟩
  have h := norm_Lmap_ge c y
  rw [hy] at h
  nlinarith [norm_nonneg y]

lemma isConnected_compl_closedBall' (r : ℝ) : IsConnected (closedBall (0 : ℂ) r)ᶜ := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [closedBall_eq_empty.mpr hr, compl_empty]
    exact isConnected_univ
  have hc : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _
  let φ : ℂ → ℂ := fun z => (1 + r / ‖z‖) • z
  have hφ : ContinuousOn φ ({0}ᶜ : Set ℂ) := by
    exact (continuousOn_const.add (continuousOn_const.div continuous_norm.continuousOn
      (fun z hz => norm_ne_zero_iff.mpr hz))).smul continuousOn_id
  have himg : φ '' ({0}ᶜ : Set ℂ) = (closedBall (0 : ℂ) r)ᶜ := by
    ext w
    simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_closedBall, dist_zero_right, not_le]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have : ‖φ z‖ = ‖z‖ + r := by
        simp only [φ, norm_smul, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity)]
        field_simp
      rw [this]; linarith
    · intro hw
      have hw0 : 0 < ‖w‖ := by linarith
      refine ⟨((‖w‖ - r) / ‖w‖) • w, ?_, ?_⟩
      · intro h
        rcases smul_eq_zero.mp h with h | h
        · have : ‖w‖ - r = 0 := by
            rcases div_eq_zero_iff.mp h with h | h
            · exact h
            · linarith
          linarith
        · rw [h, norm_zero] at hw0; linarith
      · have hn : ‖((‖w‖ - r) / ‖w‖) • w‖ = ‖w‖ - r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hw0.le)]
          field_simp
        simp only [φ, hn, smul_smul]
        have hs : (1 + r / (‖w‖ - r)) * ((‖w‖ - r) / ‖w‖) = 1 := by
          field_simp [show ‖w‖ - r ≠ 0 by linarith]
          ring
        rw [hs, one_smul]
  rw [← himg]
  exact hc.image φ hφ

lemma circle_mean {F : ℂ → ℂ} {s r : ℝ} (hF : DifferentiableOn ℂ F (ball 0 s)) (hr : 0 < r)
    (hrs : r < s) : ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 r θ) = 2 * π * F 0 := by
  have h := (hF.mono (closedBall_subset_ball hrs)).circleIntegral_sub_inv_smul (mem_ball_self hr)
  simp only [circleIntegral, deriv_circleMap, sub_zero, smul_eq_mul] at h
  have hne : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ => circleMap_ne_center hr.ne'
  have he : ∀ θ : ℝ, circleMap 0 r θ * I * ((circleMap 0 r θ)⁻¹ * F (circleMap 0 r θ)) =
      I * F (circleMap 0 r θ) := by
    intro θ
    field_simp [hne θ]
  simp_rw [he, intervalIntegral.integral_const_mul] at h
  apply mul_left_cancel₀ I_ne_zero
  rw [h]
  ring

lemma integral_rot (φ : ℂ → ℂ) (hφ : Measurable φ) (a : ℂ) (ha : ‖a‖ = 1) :
    ∫ z, φ (z * a) = ∫ z, φ z := by
  let T : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ
  have hdet : LinearMap.det (T : ℂ →ₗ[ℝ] ℂ) = 1 := by
    have := real_det_smulRight a
    rw [ha, one_pow] at this
    exact this
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
    (f := (T : ℂ →ₗ[ℝ] ℂ)) (by rw [hdet]; norm_num)
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hmap
  have hT : ∀ z, T z = z * a := fun z => rfl
  calc ∫ z, φ (z * a) = ∫ z, φ ((T : ℂ →ₗ[ℝ] ℂ) z) := rfl
    _ = ∫ z, φ z ∂(Measure.map (T : ℂ →ₗ[ℝ] ℂ) volume) :=
        (integral_map T.continuous.measurable.aemeasurable hφ.aestronglyMeasurable).symm
    _ = ∫ z, φ z := by rw [hmap]

lemma laurent {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ f (closedBall 0 R)ᶜ)
    (hO : (fun z : ℂ => f z - z) =O[cobounded ℂ] fun z : ℂ => z⁻¹) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R⁻¹) ∧ G 0 = 0 ∧
      ∀ z : ℂ, R < ‖z‖ → f z = z + G z⁻¹ := by
  let g : ℂ → ℂ := fun ζ => f ζ⁻¹ - ζ⁻¹
  refine ⟨update g 0 0, ?_, by simp, ?_⟩
  · have hs : ball (0 : ℂ) R⁻¹ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 (inv_pos.mpr hR)
    refine (differentiableOn_compl_singleton_and_continuousAt_iff hs).mp ⟨?_, ?_⟩
    · have hg : DifferentiableOn ℂ g (ball 0 R⁻¹ \ {0}) := by
        intro ζ hζ
        have hζ0 : ζ ≠ 0 := hζ.2
        have h1 : ‖ζ‖ < R⁻¹ := by simpa using hζ.1
        have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
        have hlt : R < ‖ζ⁻¹‖ := by rw [norm_inv]; exact (lt_inv_comm₀ hR hpos).2 h1
        have hmem : ζ⁻¹ ∈ (closedBall (0 : ℂ) R)ᶜ := by
          simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hlt
        have hf : DifferentiableAt ℂ f ζ⁻¹ :=
          hd.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds hmem)
        exact ((hf.comp ζ (differentiableAt_inv hζ0)).sub (differentiableAt_inv hζ0)).differentiableWithinAt
      refine hg.congr ?_
      intro ζ hζ
      exact update_of_ne hζ.2 _ _
    · rw [continuousAt_update_same]
      have h1 := hO.comp_tendsto tendsto_inv₀_nhdsNE_zero
      have h2 : Tendsto (fun ζ : ℂ => ζ⁻¹⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        simp only [inv_inv]
        exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      exact h1.trans_tendsto h2
  · intro z hz
    have hz0 : z⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.mp (lt_trans hR hz))
    rw [update_of_ne hz0]
    simp only [g, inv_inv]
    ring

lemma outer {f : ℂ → ℂ} {P K η : ℝ} {c : ℂ} (hP : 0 < P) (hη : 0 ≤ η) (hc : ‖c‖ ≤ 1 / 2)
    (hcont : ContinuousOn f {z | P ≤ ‖z‖})
    (hopen : IsOpen (f '' (closedBall 0 P)ᶜ))
    (hK : ∀ z, P ≤ ‖z‖ → ‖f z - z‖ ≤ K)
    (hcirc : ∀ z, ‖z‖ = P → ‖f z - Lmap c z‖ ≤ η) :
    (f '' (closedBall 0 P)ᶜ)ᶜ ⊆ Lmap c '' closedBall 0 (P + 2 * η) := by
  set r := P + 2 * η with hr
  set U := f '' (closedBall (0 : ℂ) P)ᶜ with hU
  have hbij := Lmap_bijective (c := c) (by linarith)
  have hLc : Continuous (Lmap c) := LinearMap.continuous_of_finiteDimensional _
  set V := Lmap c '' (closedBall (0 : ℂ) r)ᶜ with hV
  have hVeq : V = (Lmap c '' closedBall 0 r)ᶜ := image_compl_eq hbij
  have hVc : IsPreconnected V :=
    ((isConnected_compl_closedBall' r).image _ hLc.continuousOn).isPreconnected
  have hmemS : ∀ z : ℂ, z ∈ (closedBall (0 : ℂ) P)ᶜ ↔ P < ‖z‖ := by
    intro z; simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  have hc0 := norm_nonneg c
  have hne : (V ∩ U).Nonempty := by
    set x : ℝ := 2 * r + |K| + P + 1 with hx
    have hxn : ‖(x : ℂ)‖ = x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hxP : P < x := by have := abs_nonneg K; linarith
    refine ⟨f x, ?_, ⟨(x : ℂ), (hmemS _).2 (by rw [hxn]; exact hxP), rfl⟩⟩
    rw [hVeq]
    rintro ⟨y, hy, hxy⟩
    have h1 := norm_Lmap_le c y
    rw [hxy] at h1
    have hy' : ‖y‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hy
    have h2 := hK x (by rw [hxn]; exact hxP.le)
    have h3 := norm_sub_norm_le (x : ℂ) (f x)
    rw [hxn, norm_sub_rev] at h3
    have := le_abs_self K
    nlinarith [norm_nonneg y]
  have hcl : closure U ∩ V ⊆ U := by
    rintro w ⟨hwU, hwV⟩
    set Q := ‖w‖ + 1 + |K| with hQ
    set T := {z : ℂ | P ≤ ‖z‖ ∧ ‖z‖ ≤ Q} with hT
    have hTc : IsCompact T := by
      apply (isCompact_closedBall (0 : ℂ) Q).of_isClosed_subset
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      · intro z hz; simpa [mem_closedBall, dist_zero_right] using hz.2
    have hfT : IsCompact (f '' T) := hTc.image_of_continuousOn (hcont.mono fun z hz => hz.1)
    have hwT : w ∈ f '' T := by
      apply hfT.isClosed.closure_subset
      rw [_root_.mem_closure_iff] at hwU ⊢
      intro o ho hwo
      obtain ⟨_, hz1, ⟨z, hz, rfl⟩⟩ :=
        hwU (o ∩ ball w 1) (ho.inter isOpen_ball) ⟨hwo, mem_ball_self one_pos⟩
      refine ⟨f z, hz1.1, z, ⟨((hmemS z).1 hz).le, ?_⟩, rfl⟩
      have hd1 : dist (f z) w < 1 := hz1.2
      rw [dist_eq_norm] at hd1
      have h3 := norm_sub_norm_le z (f z)
      rw [norm_sub_rev] at h3
      have h4 := hK z ((hmemS z).1 hz).le
      have h5 := norm_sub_norm_le (f z) w
      have := le_abs_self K
      linarith
    obtain ⟨z, hzT, rfl⟩ := hwT
    rcases eq_or_lt_of_le hzT.1 with h | h
    · exfalso
      rw [hVeq] at hwV
      apply hwV
      obtain ⟨y, hy, hyn⟩ := Lmap_preimage_small hc (f z - Lmap c z)
      refine ⟨z + y, ?_, ?_⟩
      · simp only [mem_closedBall, dist_zero_right]
        have := hcirc z h.symm
        have := norm_add_le z y
        linarith
      · rw [map_add, hy]; ring
    · exact ⟨z, (hmemS z).2 h, rfl⟩
  have hsub : V ⊆ U := hVc.subset_of_closure_inter_subset hopen hne hcl
  intro w hw
  by_contra hw'
  exact hw (hsub (by rw [hVeq]; exact hw'))

lemma annulus_mean_zero {k : ℂ → ℂ} {R ρ P Mk : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hk : DifferentiableOn ℂ k (ball 0 R⁻¹)) (hk0 : k 0 = 0) (hkm : Measurable k)
    (hMk : ∀ ζ : ℂ, ‖ζ‖ ≤ ρ⁻¹ → ‖k ζ‖ ≤ Mk) :
    ∫ z in {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < P}, k z⁻¹ = 0 := by
  set A := {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < P} with hA
  have hρ : 0 < ρ := hR.trans hRρ
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hAsub : A ⊆ ball 0 P := fun z hz => by simpa [mem_ball, dist_zero_right] using hz.2
  have hAfin : volume A < ⊤ := (measure_mono hAsub).trans_lt measure_ball_lt_top
  set u : ℂ → ℂ := fun z => k z⁻¹ with hu
  have hum : Measurable u := hkm.comp measurable_inv
  have hub : ∀ z ∈ A, ‖u z‖ ≤ Mk := by
    intro z hz
    apply hMk
    rw [norm_inv]
    exact inv_anti₀ hρ hz.1.le
  have hrotmem : ∀ (α : ℝ) (z : ℂ), z * exp (-(α : ℂ) * I) ∈ A ↔ z ∈ A := by
    intro α z
    have ha : ‖exp (-(α : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    simp only [A, mem_setOf_eq, norm_mul, ha, mul_one]
  have hrot : ∀ α : ℝ, ∫ z in A, u (z * exp (-(α : ℂ) * I)) = ∫ z in A, u z := by
    intro α
    have ha : ‖exp (-(α : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [← integral_indicator hAm, ← integral_indicator hAm]
    rw [← integral_rot (A.indicator u) (hum.indicator hAm) _ ha]
    congr 1
    ext z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem ((hrotmem α z).2 hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt (hrotmem α z).1 hz)]
  have hinner : ∀ z ∈ A, ∫ α in (0 : ℝ)..2 * π, u (z * exp (-(α : ℂ) * I)) = 0 := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hρ.trans hz.1)
    set w := z⁻¹ with hw
    have hw0 : w ≠ 0 := inv_ne_zero hz0
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set a : ℂ := w / (‖w‖ : ℂ) with ha
    have ha1 : ‖a‖ = 1 := by
      rw [ha, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hwpos.ne']
    let F : ℂ → ℂ := fun ζ => k (a * ζ)
    have hF : DifferentiableOn ℂ F (ball 0 R⁻¹) := by
      refine hk.comp ((differentiable_const a).mul differentiable_id).differentiableOn ?_
      intro ζ hζ
      simpa [mem_ball, dist_zero_right, norm_mul, ha1] using hζ
    have hwlt : ‖w‖ < R⁻¹ := by
      rw [hw, norm_inv]
      exact inv_strictAnti₀ hR (hRρ.trans hz.1)
    have hmean := circle_mean hF hwpos hwlt
    have heq : ∀ α : ℝ, u (z * exp (-(α : ℂ) * I)) = F (circleMap 0 ‖w‖ α) := by
      intro α
      simp only [u, F, circleMap, zero_add]
      congr 1
      have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
      rw [ha, mul_inv, ← Complex.exp_neg, hw]
      field_simp
      ring_nf
      rw [mul_inv_cancel₀ (by exact_mod_cast (norm_ne_zero_iff.mpr (inv_ne_zero hz0)))]
    simp_rw [heq]
    rw [hmean]
    simp [F, hk0]
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π)) with hμ
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hAfin.ne
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hcont : Continuous (fun p : ℝ × ℂ => p.2 * exp (-(p.1 : ℂ) * I)) := by fun_prop
  have hint : Integrable (uncurry fun (α : ℝ) (z : ℂ) => u (z * exp (-(α : ℂ) * I)))
      (μ.prod (volume.restrict A)) := by
    refine Integrable.of_bound (hum.comp hcont.measurable).aestronglyMeasurable Mk ?_
    rw [hμ, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hAm)] with p hp
    exact hub _ ((hrotmem p.1 p.2).2 hp.2)
  have hswap := integral_integral_swap hint
  simp only [hrot] at hswap
  rw [integral_const] at hswap
  have hR2 : ∫ z in A, (∫ α, u (z * exp (-(α : ℂ) * I)) ∂μ) = 0 := by
    rw [← integral_zero ℂ ℂ]
    refine setIntegral_congr_fun hAm ?_
    intro z hz
    dsimp only
    rw [hμ, ← intervalIntegral.integral_of_le (by positivity)]
    exact hinner z hz
  rw [hR2] at hswap
  have hμr : μ.real univ = 2 * π := by
    rw [hμ, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
    ring
  rw [hμr] at hswap
  have h2 : (2 * π : ℝ) ≠ 0 := by positivity
  exact (smul_eq_zero.mp hswap).resolve_left h2


lemma volume_ball_eq (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball a r) = ENNReal.ofReal (π * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

lemma volume_closedBall_eq (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall a r) = ENNReal.ofReal (π * r ^ 2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

lemma core {f : ℂ → ℂ} {R ρ η : ℝ} (hR : 0 < R) (hRρ : R < ρ) (hη : 0 < η)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)ᶜ) (hinj : InjOn f (closedBall 0 R)ᶜ)
    (G : ℂ → ℂ) (hGd : DifferentiableOn ℂ G (ball 0 R⁻¹)) (hG0 : G 0 = 0)
    (hfG : ∀ z : ℂ, R < ‖z‖ → f z = z + G z⁻¹) :
    volume ((f '' (closedBall (0 : ℂ) ρ)ᶜ)ᶜ) ≤ ENNReal.ofReal (π * ρ ^ 2 + η) := by
  have hρ : 0 < ρ := hR.trans hRρ
  have hsub : closedBall (0 : ℂ) ρ⁻¹ ⊆ ball 0 R⁻¹ := closedBall_subset_ball (inv_strictAnti₀ hR hRρ)
  have hball : ball (0 : ℂ) R⁻¹ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (inv_pos.2 hR)
  set d1 := dslope G 0 with hd1def
  set d2 := dslope d1 0 with hd2def
  set b := d1 0 with hbdef
  have hd1 : DifferentiableOn ℂ d1 (ball 0 R⁻¹) := (differentiableOn_dslope hball).2 hGd
  have hd2 : DifferentiableOn ℂ d2 (ball 0 R⁻¹) := (differentiableOn_dslope hball).2 hd1
  have hGexp : ∀ ζ, G ζ = b * ζ + ζ ^ 2 * d2 ζ := by
    intro ζ
    have h1 := sub_smul_dslope G 0 ζ
    have h2 := sub_smul_dslope d1 0 ζ
    simp only [sub_zero, smul_eq_mul, hG0] at h1 h2
    rw [← h1]
    linear_combination (-ζ) * h2
  have hnorm_inv : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z⁻¹‖ ≤ ρ⁻¹ := by
    intro z hz
    rw [norm_inv]
    exact inv_anti₀ hρ hz
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) ρ⁻¹).exists_bound_of_continuousOn
    (hGd.continuousOn.mono hsub)
  obtain ⟨M2', hM2'⟩ := (isCompact_closedBall (0 : ℂ) ρ⁻¹).exists_bound_of_continuousOn
    (hd2.continuousOn.mono hsub)
  set M2 := max M2' 0 with hM2def
  have hM2 : 0 ≤ M2 := le_max_right _ _
  set k : ℂ → ℂ := fun ζ => ζ ^ 2 * deriv G ζ with hkdef
  have hk : DifferentiableOn ℂ k (ball 0 R⁻¹) :=
    (differentiableOn_id.pow 2).mul (hGd.deriv isOpen_ball)
  obtain ⟨Mk, hMk⟩ := (isCompact_closedBall (0 : ℂ) ρ⁻¹).exists_bound_of_continuousOn
    (hk.continuousOn.mono hsub)
  have hkm : Measurable k := (measurable_id.pow_const 2).mul (measurable_deriv G)
  have hderf : ∀ z : ℂ, R < ‖z‖ → HasDerivAt f (1 - k z⁻¹) z := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hR.trans hz)
    have hzi : z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
      rw [mem_ball, dist_zero_right, norm_inv]; exact inv_strictAnti₀ hR hz
    have hG' : HasDerivAt G (deriv G z⁻¹) z⁻¹ :=
      (hGd.differentiableAt (isOpen_ball.mem_nhds hzi)).hasDerivAt
    have h1 := (hasDerivAt_id z).add (hG'.comp z (hasDerivAt_inv hz0))
    have hev : f =ᶠ[𝓝 z] fun w => id w + (G ∘ Inv.inv) w := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      simp only [id, Function.comp]
      exact hfG w hw
    have h2 := h1.congr_of_eventuallyEq hev
    refine h2.congr_deriv ?_
    show _ = 1 - z⁻¹ ^ 2 * deriv G z⁻¹
    simp only [id, Function.comp, inv_pow]
    ring
  -- choice of the outer radius
  set C0 := π * (4 * M2 + 4 * M2 ^ 2) with hC0
  have hC0n : 0 ≤ C0 := by positivity
  set P := max (max (ρ + 1) 1) (max (2 * ‖b‖ + 1) (C0 / η + 1)) with hPdef
  have hPρ : ρ + 1 ≤ P := le_trans (le_max_left _ _) (le_max_left _ _)
  have hP1 : 1 ≤ P := le_trans (le_max_right _ _) (le_max_left _ _)
  have hPb : 2 * ‖b‖ + 1 ≤ P := le_trans (le_max_left _ _) (le_max_right _ _)
  have hPC : C0 / η + 1 ≤ P := le_trans (le_max_right _ _) (le_max_right _ _)
  have hPpos : 0 < P := by linarith
  set c : ℂ := b / (P : ℂ) ^ 2 with hcdef
  have hcn : ‖c‖ = ‖b‖ / P ^ 2 := by
    rw [hcdef, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPpos]
  have hc : ‖c‖ ≤ 1 / 2 := by
    rw [hcn, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg b]
  set η1 := M2 / P ^ 2 with hη1def
  have hcont : ContinuousOn f {z | P ≤ ‖z‖} := by
    refine hd.continuousOn.mono fun z hz => ?_
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    have : P ≤ ‖z‖ := hz
    linarith
  have hSPR : (closedBall (0 : ℂ) P)ᶜ ⊆ (closedBall 0 R)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall (by linarith))
  have hopen : IsOpen (f '' (closedBall 0 P)ᶜ) := by
    have han : AnalyticOnNhd ℂ f (closedBall 0 P)ᶜ :=
      (hd.mono hSPR).analyticOnNhd isClosed_closedBall.isOpen_compl
    rcases han.is_constant_or_isOpen (isConnected_compl_closedBall' P).isPreconnected with
      ⟨w, hw⟩ | h
    · exfalso
      have hm : ∀ t : ℝ, 0 < t → ((P + t : ℝ) : ℂ) ∈ (closedBall (0 : ℂ) P)ᶜ := by
        intro t ht
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, Complex.norm_real,
          Real.norm_eq_abs]
        rw [abs_of_pos (by linarith)]
        linarith
      have h1 := hm 1 one_pos
      have h2 := hm 2 two_pos
      have := hinj (hSPR h1) (hSPR h2) ((hw _ h1).trans (hw _ h2).symm)
      have := congrArg Complex.re this
      simp at this
    · exact h _ subset_rfl isClosed_closedBall.isOpen_compl
  have hK' : ∀ z : ℂ, P ≤ ‖z‖ → ‖f z - z‖ ≤ K := by
    intro z hz
    rw [hfG z (by linarith), add_sub_cancel_left]
    exact hK _ (by
      simpa [mem_closedBall, dist_zero_right] using hnorm_inv z (by linarith))
  have hcirc : ∀ z : ℂ, ‖z‖ = P → ‖f z - Lmap c z‖ ≤ η1 := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; linarith
    rw [hfG z (by linarith), Lmap_apply, hGexp]
    have hconj : (starRingEnd ℂ) z = (P : ℂ) ^ 2 / z := by
      rw [eq_div_iff hz0, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      push_cast
      ring
    rw [hconj]
    have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
    have he : z + (b * z⁻¹ + z⁻¹ ^ 2 * d2 z⁻¹) - (z + c * ((P : ℂ) ^ 2 / z)) =
        z⁻¹ ^ 2 * d2 z⁻¹ := by
      rw [hcdef]
      field_simp
      ring
    rw [he, norm_mul, norm_pow, norm_inv, hz]
    have hb2 := hM2' z⁻¹ (by
      simpa [mem_closedBall, dist_zero_right] using hnorm_inv z (by linarith))
    calc (P⁻¹) ^ 2 * ‖d2 z⁻¹‖ ≤ (P⁻¹) ^ 2 * M2 :=
          mul_le_mul_of_nonneg_left (hb2.trans (le_max_left _ _)) (by positivity)
      _ = η1 := by rw [hη1def]; field_simp
  have hη1n : 0 ≤ η1 := by positivity
  have hout := outer hPpos hη1n hc hcont hopen hK' hcirc
  set r := P + 2 * η1 with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hvolL : volume (Lmap c '' closedBall 0 r) ≤ ENNReal.ofReal (π * r ^ 2) := by
    rw [Measure.addHaar_image_linearMap, det_Lmap, volume_closedBall_eq 0 hr0]
    have habs : |1 - ‖c‖ ^ 2| ≤ 1 := by
      have := norm_nonneg c
      rw [abs_le]; constructor <;> nlinarith
    calc ENNReal.ofReal |1 - ‖c‖ ^ 2| * ENNReal.ofReal (π * r ^ 2)
        ≤ 1 * ENNReal.ofReal (π * r ^ 2) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.2 habs) bot_le
      _ = ENNReal.ofReal (π * r ^ 2) := one_mul _
  -- the annulus
  set A := {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < P} with hAdef
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hAR : A ⊆ (closedBall 0 R)ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    exact hRρ.trans hz.1
  have hAsub : A ⊆ ball 0 P := fun z hz => by simpa [mem_ball, dist_zero_right] using hz.2
  have hAfin : volume A < ⊤ := (measure_mono hAsub).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hAfin.ne
  have hder : ∀ x ∈ A, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (1 - k x⁻¹)).restrictScalars ℝ) A x :=
    fun x hx => ((hderf x (hRρ.trans hx.1)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hJ : ∫⁻ z in A, ENNReal.ofReal (‖1 - k z⁻¹‖ ^ 2) = volume (f '' A) := by
    have := lintegral_abs_det_fderiv_eq_addHaar_image volume hAm hder (hinj.mono hAR)
    simpa only [real_det_smulRight, abs_pow, abs_norm] using this
  have hfAm : MeasurableSet (f '' A) := measurable_image_of_fderivWithin hAm hder (hinj.mono hAR)
  have hum : Measurable (fun z : ℂ => k z⁻¹) := hkm.comp measurable_inv
  have hui : Integrable (fun z : ℂ => k z⁻¹) (volume.restrict A) := by
    refine Integrable.of_bound hum.aestronglyMeasurable Mk ?_
    filter_upwards [ae_restrict_mem hAm] with z hz
    exact hMk _ (by simpa [mem_closedBall, dist_zero_right] using hnorm_inv z hz.1.le)
  have hmz := annulus_mean_zero (P := P) hR hRρ hk (by simp [hkdef]) hkm
    (fun ζ hζ => hMk ζ (by simpa [mem_closedBall, dist_zero_right] using hζ))
  have hre : ∫ z in A, (k z⁻¹).re = 0 := by
    have := integral_re hui
    simp only [RCLike.re_to_complex] at this
    rw [this, hmz, Complex.zero_re]
  have hire : Integrable (fun z : ℂ => (k z⁻¹).re) (volume.restrict A) := hui.re
  have hlow : volume A ≤ volume (f '' A) := by
    rw [← hJ]
    have hsq : Integrable (fun z : ℂ => ‖1 - k z⁻¹‖ ^ 2) (volume.restrict A) := by
      refine Integrable.of_bound ((measurable_const.sub hum).norm.pow_const 2).aestronglyMeasurable
        ((1 + Mk) ^ 2) ?_
      filter_upwards [ae_restrict_mem hAm] with z hz
      have hb := hMk z⁻¹ (by simpa [mem_closedBall, dist_zero_right] using hnorm_inv z hz.1.le)
      have h1 : ‖1 - k z⁻¹‖ ≤ 1 + Mk := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h1 : ∫ z in A, (1 - 2 * (k z⁻¹).re) = volume.real A := by
      rw [integral_sub (integrable_const 1) (hire.const_mul 2), integral_const_mul, hre]
      simp
    have h2 : ∫ z in A, (1 - 2 * (k z⁻¹).re) ≤ ∫ z in A, ‖1 - k z⁻¹‖ ^ 2 := by
      refine integral_mono ((integrable_const 1).sub (hire.const_mul 2)) hsq fun z => ?_
      show 1 - 2 * (k z⁻¹).re ≤ ‖1 - k z⁻¹‖ ^ 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      nlinarith [sq_nonneg (k z⁻¹).re, sq_nonneg (k z⁻¹).im]
    rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun z => by positivity),
      ← ofReal_measureReal hAfin.ne, ← h1]
    exact ENNReal.ofReal_le_ofReal h2
  -- assembly
  set Eρ := (f '' (closedBall (0 : ℂ) ρ)ᶜ)ᶜ with hEdef
  have hSρP : (closedBall (0 : ℂ) P)ᶜ ⊆ (closedBall (0 : ℂ) ρ)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall (by linarith))
  have h1 : Eρ ⊆ (f '' (closedBall 0 P)ᶜ)ᶜ := compl_subset_compl.2 (image_mono hSρP)
  have h2 : f '' A ⊆ (f '' (closedBall 0 P)ᶜ)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have hwz' := hinj (hSPR hw) (hAR hz) hwz
    subst hwz'
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hw
    linarith [hz.2]
  have hAρ : A ⊆ (closedBall (0 : ℂ) ρ)ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    exact hz.1
  have hdisj : Disjoint Eρ (f '' A) :=
    disjoint_left.2 fun w hw hw' => hw (image_mono hAρ hw')
  have hsum : volume Eρ + volume (f '' A) ≤ ENNReal.ofReal (π * r ^ 2) := by
    rw [← measure_union hdisj hfAm]
    exact (measure_mono ((union_subset h1 h2).trans hout)).trans hvolL
  have hAunion : A ∪ closedBall 0 ρ = ball (0 : ℂ) P := by
    ext z
    simp only [hAdef, mem_union, mem_setOf_eq, mem_closedBall, mem_ball, dist_zero_right]
    constructor
    · rintro (⟨_, h⟩ | h)
      · exact h
      · linarith
    · intro h
      by_cases h' : ‖z‖ ≤ ρ
      · exact Or.inr h'
      · exact Or.inl ⟨lt_of_not_ge h', h⟩
  have hAdisj : Disjoint A (closedBall 0 ρ) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    simp only [mem_closedBall, dist_zero_right] at hz'
    linarith [hz.1]
  have hvolA : volume A + ENNReal.ofReal (π * ρ ^ 2) = ENNReal.ofReal (π * P ^ 2) := by
    rw [← volume_closedBall_eq 0 hρ.le, ← measure_union hAdisj measurableSet_closedBall, hAunion,
      volume_ball_eq 0 hPpos.le]
  have hcomb : volume Eρ + ENNReal.ofReal (π * P ^ 2) ≤
      ENNReal.ofReal (π * r ^ 2) + ENNReal.ofReal (π * ρ ^ 2) := by
    rw [← hvolA, ← add_assoc]
    exact add_le_add_left ((add_le_add_right hlow _).trans hsum) _
  have hEfin : volume Eρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hsum)
  rw [← ENNReal.ofReal_toReal hEfin] at hcomb ⊢
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
  apply ENNReal.ofReal_le_ofReal
  set t := P⁻¹ with htdef
  have ht0 : 0 < t := inv_pos.2 hPpos
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hP1
  have hPt : P * t = 1 := mul_inv_cancel₀ hPpos.ne'
  have hη1t : η1 = M2 * t ^ 2 := by rw [hη1def, htdef, div_eq_mul_inv, inv_pow]
  have hr2 : π * r ^ 2 - π * P ^ 2 = π * (4 * M2 * t + 4 * M2 ^ 2 * t ^ 4) := by
    rw [hrdef, hη1t]
    linear_combination (4 * π * M2 * t) * hPt
  have ht4 : t ^ 4 ≤ t := by
    have : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1
    nlinarith
  have hb1 : 4 * M2 * t + 4 * M2 ^ 2 * t ^ 4 ≤ (4 * M2 + 4 * M2 ^ 2) * t := by
    nlinarith [sq_nonneg M2]
  have hCt : C0 * t ≤ η := by
    have hC : C0 ≤ η * P := by
      have := (div_le_iff₀ hη).1 (by linarith : C0 / η ≤ P - 1)
      nlinarith
    calc C0 * t ≤ η * P * t := mul_le_mul_of_nonneg_right hC ht0.le
      _ = η := by rw [mul_assoc, hPt, mul_one]
  have hπ := Real.pi_pos
  have : π * r ^ 2 - π * P ^ 2 ≤ η := by
    rw [hr2]
    calc π * (4 * M2 * t + 4 * M2 ^ 2 * t ^ 4) ≤ π * ((4 * M2 + 4 * M2 ^ 2) * t) :=
          mul_le_mul_of_nonneg_left hb1 hπ.le
      _ = C0 * t := by rw [hC0]; ring
      _ ≤ η := hCt
  linarith

theorem solution_H2 : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H2 := by
  intro f R hR hd hinj hO
  obtain ⟨G, hGd, hG0, hfG⟩ := laurent hR hd hO
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  set e : ℝ := (ε : ℝ) with he
  have he0 : 0 < e := hε
  set t0 := min 1 (e / (4 * π * (2 * R + 1))) with ht0
  have ht0pos : 0 < t0 := lt_min one_pos (by positivity)
  have ht01 : t0 ≤ 1 := min_le_left _ _
  have ht0e : t0 ≤ e / (4 * π * (2 * R + 1)) := min_le_right _ _
  set ρ := R + t0 with hρdef
  have hRρ : R < ρ := by linarith
  have hcore := core hR hRρ (by positivity : 0 < e / 4) hd hinj G hGd hG0 hfG
  have hsub : (f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ ⊆ (f '' (closedBall (0 : ℂ) ρ)ᶜ)ᶜ :=
    compl_subset_compl.2 (image_mono (compl_subset_compl.2 (closedBall_subset_closedBall hRρ.le)))
  have hπ := Real.pi_pos
  have hbound : π * ρ ^ 2 + e / 4 ≤ π * R ^ 2 + e := by
    have h1 : π * ρ ^ 2 - π * R ^ 2 = π * t0 * (2 * R + t0) := by rw [hρdef]; ring
    have h2 : π * t0 * (2 * R + t0) ≤ π * t0 * (2 * R + 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : π * t0 * (2 * R + 1) ≤ e / 4 := by
      have := mul_le_mul_of_nonneg_left ht0e (show 0 ≤ π * (2 * R + 1) by positivity)
      calc π * t0 * (2 * R + 1) = π * (2 * R + 1) * t0 := by ring
        _ ≤ π * (2 * R + 1) * (e / (4 * π * (2 * R + 1))) := this
        _ = e / 4 := by field_simp
    linarith
  calc volume ((f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ)
      ≤ volume ((f '' (closedBall (0 : ℂ) ρ)ᶜ)ᶜ) := measure_mono hsub
    _ ≤ ENNReal.ofReal (π * ρ ^ 2 + e / 4) := hcore
    _ ≤ ENNReal.ofReal (π * R ^ 2 + e) := ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal (π * R ^ 2) + ε := by
        rw [ENNReal.ofReal_add (by positivity) he0.le, he, ENNReal.ofReal_coe_nnreal]

end GronwallArea

end

theorem OMA.solution : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H2 := GronwallArea.solution_H2
