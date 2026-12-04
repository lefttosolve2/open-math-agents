import OMAStatements.S_mo_478101

open OMA.S_mo_478101 MeasureTheory Filter
open scoped ContDiff FourierTransform InnerProductSpace Topology ENNReal Convolution NNReal

namespace OMA.Moll478101

lemma mlp {n : ℕ} (a : Eucl n → ℂ) (ha : Continuous a)
    (C : ℝ) (hC : ∀ x, ‖a x‖ ≤ C) (f : L2 n) : MemLp (fun x => a x * f x) 2 volume := by
  refine (Lp.memLp f).of_le_mul ?_ (c := C) ?_
  · exact ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

set_option maxHeartbeats 2000000 in
noncomputable def mult {n : ℕ} (a : Eucl n → ℂ) (ha : Continuous a)
    (C : ℝ) (hC : ∀ x, ‖a x‖ ≤ C) : L2 n →L[ℂ] L2 n := by
  let H := mlp a ha C hC
  refine LinearMap.mkContinuous ⟨⟨fun f => (H f).toLp _, ?_⟩, ?_⟩ C ?_
  · intro f g
    apply Lp.ext
    filter_upwards [(H (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((H f).toLp _) ((H g).toLp _), (H f).coeFn_toLp, (H g).coeFn_toLp]
      with x h₁ h₂ h₃ h₄ h₅
    simp only [Pi.add_apply] at h₂ h₃
    rw [h₁, h₂, h₃, h₄, h₅, mul_add]
  · intro c f
    apply Lp.ext
    filter_upwards [(H (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((H f).toLp _), (H f).coeFn_toLp] with x h₁ h₂ h₃ h₄
    simp only [Pi.smul_apply] at h₂ h₃
    simp only [RingHom.id_apply]
    rw [h₁, h₂, h₃, h₄, smul_eq_mul, smul_eq_mul, mul_left_comm]
  · intro f
    change ‖(H f).toLp _‖ ≤ C * ‖f‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(H f).coeFn_toLp] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

lemma mult_ae {n : ℕ} (a : Eucl n → ℂ) (ha : Continuous a)
    (C : ℝ) (hC : ∀ x, ‖a x‖ ≤ C) (f : L2 n) :
    mult a ha C hC f =ᵐ[volume] fun x => a x * f x :=
  (mlp a ha C hC f).coeFn_toLp

noncomputable def weight {n : ℕ} (s : ℝ) (x : Eucl n) : ℂ :=
  (Real.rpow (1 + ‖x‖ ^ 2) (s / 2) : ℂ)

lemma continuous_weight {n : ℕ} (s : ℝ) : Continuous (weight (n := n) s) := by
  apply Complex.continuous_ofReal.comp
  exact (continuous_const.add (continuous_norm.pow 2)).rpow_const
    (fun x : Eucl n => Or.inl (show 1 + ‖x‖ ^ 2 ≠ 0 by positivity))

lemma schwartz_bound {n : ℕ} (s : ℝ) (u : SchwartzMap (Eucl n) ℂ) :
    ∃ C : ℝ, ∀ x, ‖weight s x * u x‖ ≤ C := by
  obtain ⟨m, hm⟩ := exists_nat_ge (s / 2)
  obtain ⟨C, hC⟩ := u.decay' (2*m) 0
  obtain ⟨D, hD⟩ := u.decay' 0 0
  have hc (x) : ‖x‖ ^ (2*m) * ‖u x‖ ≤ C := by
    change ‖x‖ ^ (2*m) * ‖u.toFun x‖ ≤ C
    simpa using hC x
  have hd (x) : ‖u x‖ ≤ D := by
    change ‖u.toFun x‖ ≤ D
    simpa using hD x
  refine ⟨2^m * max C D, fun x => ?_⟩
  have hpos : 0 ≤ Real.rpow (1 + ‖x‖ ^ 2) (s / 2) := Real.rpow_nonneg (by positivity) _
  have hw : ‖weight s x‖ ≤ (1 + ‖x‖ ^ 2) ^ m := by
    rw [weight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    have hh : 1 ≤ 1 + ‖x‖ ^ (2 : ℕ) := by linarith [sq_nonneg ‖x‖]
    exact (Real.rpow_le_rpow_of_exponent_le hh hm).trans_eq (Real.rpow_natCast _ _)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  by_cases hx : ‖x‖ ≤ 1
  · calc
      _ ≤ 2^m * ‖u x‖ := by gcongr; nlinarith [norm_nonneg x]
      _ ≤ _ := by gcongr; exact (hd x).trans (le_max_right _ _)
  · have hxp : 1 ≤ ‖x‖ := le_of_not_ge hx
    calc
      _ ≤ (2 * ‖x‖ ^ 2)^m * ‖u x‖ := by gcongr; nlinarith
      _ = 2^m * (‖x‖ ^ (2*m) * ‖u x‖) := by rw [mul_pow, pow_mul, mul_assoc]
      _ ≤ _ := by gcongr; exact (hc x).trans (le_max_left _ _)

lemma eval_mem {n : ℕ} (ρ : Eucl n → ℂ) (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (x : Eucl n) : MemLp (fun y => star (ρ (x-y))) 2 volume := by
  apply ((hρ.comp (continuous_const.sub continuous_id)).star).memLp_of_hasCompactSupport
  apply HasCompactSupport.comp_left (g := star) _ (by simp)
  simpa [sub_eq_add_neg, Function.comp_def] using
    hc.comp_homeomorph ((Homeomorph.neg (Eucl n)).trans (Homeomorph.addLeft x))

noncomputable def evalM {n : ℕ} (ρ : Eucl n → ℂ) (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (x : Eucl n) : L2 n →L[ℂ] ℂ :=
  innerSL ℂ ((eval_mem ρ hρ hc x).toLp _ : L2 n)

lemma evalM_apply {n : ℕ} (ρ : Eucl n → ℂ) (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (x : Eucl n) (f : L2 n) :
    evalM ρ hρ hc x f = mollify ρ f x := by
  unfold evalM mollify
  rw [innerSL_apply_apply, L2.inner_def, convolution_def]
  apply integral_congr_ae
  filter_upwards [(eval_mem ρ hρ hc x).coeFn_toLp] with y hy
  rw [RCLike.inner_apply, hy]
  change f y * star (star (ρ (x-y))) = f y * ρ (x-y)
  rw [star_star]

lemma rep_of_dense {n : ℕ} (ρ : Eucl n → ℂ) (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (A : L2 n →L[ℂ] L2 n)
    (e : Eucl n → (L2 n →L[ℂ] ℂ)) (he : ∀ x f, e x f = mollify ρ f x)
    (h : ∀ g : SchwartzMap (Eucl n) ℂ, mollify ρ (g.toLp 2) =ᵐ[volume] A (g.toLp 2))
    (f : L2 n) : IsContinuousRepresentative (mollify ρ f) (A f) := by
  refine ⟨hc.continuous_convolution_right _ ((Lp.memLp f).locallyIntegrable (by norm_num)) hρ, ?_⟩
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ (E := Eucl n) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  obtain ⟨u, hu⟩ := mem_closure_iff_seq_limit.mp (hd f)
  choose g hg using fun i => (hu.1 i)
  have ht : Tendsto (fun i => (g i).toLp 2) atTop (𝓝 f) := by
    convert hu.2 using 1
    funext i
    exact hg i
  have htA := (A.continuous.tendsto f).comp ht
  obtain ⟨v, hv, htAe⟩ := (tendstoInMeasure_of_tendsto_Lp htA).exists_seq_tendsto_ae
  filter_upwards [htAe, ae_all_iff.2 (fun i => h (g (v i)))] with x hx hxx
  have H := ((e x).continuous.tendsto f).comp (ht.comp hv.tendsto_atTop)
  rw [he x f] at H
  exact tendsto_nhds_unique (H.congr (fun i => (he x _).trans (hxx i))) hx

set_option maxHeartbeats 2000000 in
lemma rep_schwartz {n : ℕ} (ρ : Eucl n → ℂ) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (A : L2 n →L[ℂ] L2 n)
    (hA : ∀ f : L2 n, (𝓕 (A f) : L2 n) =ᵐ[volume]
      fun x => (𝓕 (hc.toSchwartzMap hρ) : SchwartzMap (Eucl n) ℂ) x * (𝓕 f : L2 n) x)
    (g : SchwartzMap (Eucl n) ℂ) : mollify ρ (g.toLp 2) =ᵐ[volume] A (g.toLp 2) := by
  let u := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g (hc.toSchwartzMap hρ)
  have hu : u.toLp 2 = A (g.toLp 2) := by
    apply (Lp.fourierTransformₗᵢ (Eucl n) ℂ).injective
    change 𝓕 (u.toLp 2) = 𝓕 (A (g.toLp 2))
    rw [SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    have H := hA (g.toLp 2)
    rw [SchwartzMap.toLp_fourier_eq] at H
    filter_upwards [H, SchwartzMap.coeFn_toLp (𝓕 u) (p := 2),
      SchwartzMap.coeFn_toLp (𝓕 g) (p := 2)] with x hx hux hgx
    rw [hx, hux, hgx]
    simp [u, SchwartzMap.fourier_convolution, mul_comm]
  rw [← hu]
  have hh : mollify ρ (g.toLp 2) =ᵐ[volume] (u : Eucl n → ℂ) := by
    filter_upwards with x
    rw [mollify, SchwartzMap.convolution_apply]
    apply integral_congr_ae
    filter_upwards [SchwartzMap.coeFn_toLp g (p := 2)] with y hy
    rw [hy]
    rfl
  exact hh.trans (SchwartzMap.coeFn_toLp u (p := 2)).symm

lemma lat_mono (n : ℕ) : Monotone (lattice n) := by
  apply monotone_nat_of_le_succ
  intro k x hx
  obtain ⟨h, z, hz⟩ := hx
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => 2 * z i, fun i => ?_⟩
  · have := (h i).1
    push_cast
    linarith
  · have := (h i).2
    push_cast
    linarith
  · rw [hz i, Int.cast_mul, Int.cast_ofNat, pow_succ, mul_inv_rev]
    ring_nf

noncomputable def roundPt {n : ℕ} (x : Eucl n) (k : ℕ) : Eucl n :=
  WithLp.toLp 2 (fun i => ((2 : ℝ)^k)⁻¹ * (⌊(2 : ℝ)^k * x i⌋ : ℝ))

lemma round_bounds {n : ℕ} (x : Eucl n) (k : ℕ) (i : Fin n) :
    x i - ((2 : ℝ)^k)⁻¹ ≤ roundPt x k i ∧ roundPt x k i ≤ x i := by
  change x i - ((2 : ℝ)^k)⁻¹ ≤ ((2 : ℝ)^k)⁻¹ * (⌊(2 : ℝ)^k * x i⌋ : ℝ) ∧ _
  have hp : 0 < (2 : ℝ)^k := by positivity
  have hl := Int.lt_floor_add_one ((2 : ℝ)^k * x i)
  have hu := Int.floor_le ((2 : ℝ)^k * x i)
  constructor
  · rw [inv_mul_eq_div, le_div_iff₀ hp]
    rw [sub_mul, inv_mul_cancel₀ hp.ne']
    linarith
  · change ((2 : ℝ)^k)⁻¹ * (⌊(2 : ℝ)^k * x i⌋ : ℝ) ≤ x i
    rw [inv_mul_eq_div, div_le_iff₀ hp, mul_comm (x i)]
    exact hu

lemma lat_dense (n : ℕ) : Dense (⋃ k : ℕ, lattice n (k+1)) := by
  intro x
  have ht : Tendsto (fun k : ℕ => ((2 : ℝ)^k)⁻¹) atTop (𝓝 0) := by
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have H (i : Fin n) : Tendsto (fun k : ℕ => roundPt x k i) atTop (𝓝 (x i)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k => x i - ((2 : ℝ)^k)⁻¹) (h := fun _ => x i) _ tendsto_const_nhds
      (fun k => (round_bounds x k i).1) (fun k => (round_bounds x k i).2)
    simpa using tendsto_const_nhds.sub ht
  have H' : Tendsto (roundPt x) atTop (𝓝 x) := by
    have HH : Tendsto (fun k : ℕ => (roundPt x k).ofLp) atTop (𝓝 x.ofLp) :=
      tendsto_pi_nhds.2 H
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).tendsto x.ofLp).comp HH
  apply mem_closure_of_tendsto H'
  have T (i : Fin n) : ∀ᶠ k : ℕ in atTop, roundPt x k i ∈ Set.Icc (-(k+1 : ℕ) : ℝ) (k+1 : ℕ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (|x i| + 1)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hb := round_bounds x k i
    have hh : ((2 : ℝ)^k)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have h1 := neg_abs_le (x i)
    have h2 := le_abs_self (x i)
    push_cast
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  filter_upwards [eventually_all.2 T] with k hk
  refine Set.mem_iUnion.2 ⟨k, hk, fun i => 2 * ⌊(2 : ℝ)^k * x i⌋, ?_⟩
  intro i
  change ((2 : ℝ)^k)⁻¹ * _ = _
  push_cast
  rw [pow_succ, mul_inv_rev]
  ring_nf

noncomputable def sampleK {n : ℕ} (e : Eucl n → L2 n →L[ℂ] ℂ) (j : ℕ) : Submodule ℂ (L2 n) :=
  ⨅ x : lattice n (j+1), (e x).ker

lemma mem_sampleK {n : ℕ} (e : Eucl n → L2 n →L[ℂ] ℂ) (j : ℕ) (f : L2 n) :
    f ∈ sampleK e j ↔ ∀ x ∈ lattice n (j+1), e x f = 0 := by
  simp [sampleK, Subtype.forall, LinearMap.mem_ker]

lemma closed_sampleK {n : ℕ} (e : Eucl n → L2 n →L[ℂ] ℂ) (j : ℕ) :
    IsClosed (sampleK e j : Set (L2 n)) := by
  rw [sampleK, Submodule.coe_iInf]
  exact isClosed_iInter (fun x => (e x).isClosed_ker)

lemma sample_ker {n : ℕ} (e : Eucl n → L2 n →L[ℂ] ℂ) (A : L2 n →L[ℂ] L2 n)
    (he : ∀ f, IsContinuousRepresentative (fun x => e x f) (A f)) :
    (⨅ j, sampleK e j) = A.ker := by
  ext f
  have H : A f = 0 ↔ (fun x => e x f) = 0 := by
    have h0 := Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl n))
    constructor
    · intro h
      apply Measure.eq_of_ae_eq (μ := volume) _ (he f).1 continuous_const
      exact (he f).2.trans (h ▸ h0)
    · intro h
      apply Lp.ext
      have hh := (he f).2
      rw [h] at hh
      exact hh.symm.trans h0.symm
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, H, mem_sampleK]
  constructor
  · intro h
    funext x
    apply closure_minimal _ (isClosed_eq (he f).1 continuous_const) (lat_dense n x)
    intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
    exact h j y hj
  · intro h j x hx
    exact congrFun h x

lemma proj_decreasing {n : ℕ} (K : ℕ → Submodule ℂ (L2 n))
    (hc : ∀ j, IsClosed (K j : Set (L2 n))) (hm : Antitone K) (f : L2 n)
    (hf : f ∈ (⨅ j, K j)ᗮ) : Tendsto (fun j => project (K j) (hc j) f) atTop (𝓝 0) := by
  letI (j : ℕ) : CompleteSpace ↥(K j) := (hc j).completeSpace_coe
  let U := fun j => (K j)ᗮ
  have hU : Monotone U := fun i j hij => Submodule.orthogonal_le (hm hij)
  have E : (⨆ j, U j).topologicalClosure = (⨅ j, K j)ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.iInf_orthogonal]
    congr 1
    apply iInf_congr
    intro j
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    apply SetLike.coe_injective
    exact (hc j).closure_eq
  have ht := Submodule.starProjection_tendsto_closure_iSup U hU f
  have hf' : f ∈ (⨆ j, U j).topologicalClosure := E.symm ▸ hf
  rw [Submodule.starProjection_eq_self_iff.mpr hf'] at ht
  have H := (tendsto_const_nhds (x := f)).sub ht
  simp only [sub_self] at H
  convert H using 1
  funext j
  change (K j).starProjection f = f - (K j)ᗮ.starProjection f
  rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]

lemma image_ortho {n : ℕ} (A : L2 n →L[ℂ] L2 n) (a : Eucl n → ℂ)
    (hA : ∀ f : L2 n, (𝓕 (A f) : L2 n) =ᵐ[volume] fun x => a x * (𝓕 f : L2 n) x)
    (f : L2 n) : A f ∈ A.kerᗮ := by
  intro g hg
  have hg0 : A g = 0 := hg
  have H : (fun x => a x * (𝓕 g : L2 n) x) =ᵐ[volume] 0 := by
    apply (hA g).symm.trans
    rw [hg0]
    change (Lp.fourierTransformₗᵢ (Eucl n) ℂ 0 : L2 n) =ᵐ[volume] (0 : Eucl n → ℂ)
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  rw [← Lp.inner_fourier_eq, L2.inner_def, ← integral_zero (α := Eucl n) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [H, hA f] with x hx hf
  change a x * (𝓕 g : L2 n) x = 0 at hx
  rcases mul_eq_zero.mp hx with h | h
  · simp [RCLike.inner_apply, hf, h]
  · simp [RCLike.inner_apply, h]

noncomputable def bump {n : ℕ} (m : ℕ) : ContDiffBump (0 : Eucl n) where
  rIn := ((m : ℝ)+1)⁻¹ / 2
  rOut := ((m : ℝ)+1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : 0 < ((m : ℝ)+1)⁻¹ := by positivity
    linarith

noncomputable def rho (n m : ℕ) (x : Eucl n) : ℂ := (bump m).normed volume x

lemma rho_smooth (n m : ℕ) : ContDiff ℝ ∞ (rho n m) :=
  Complex.ofRealCLM.contDiff.comp (bump m).contDiff_normed

lemma rho_compact (n m : ℕ) : HasCompactSupport (rho n m) :=
  (bump m).hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp)

lemma eps_tendsto : Tendsto (fun m : ℕ => ((m : ℝ)+1)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

lemma rho_delta (n : ℕ) (φ : Eucl n → ℂ) (hφ : Continuous φ) :
    Tendsto (fun m => ∫ x, rho n m x * φ x) atTop (𝓝 (φ 0)) := by
  have hr : Tendsto (fun m : ℕ => (bump (n := n) m).rOut) atTop (𝓝 0) := eps_tendsto
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hr
    (hφ.comp continuous_neg) (0 : Eucl n)
  simpa [convolution_def, rho, Complex.real_smul] using h

lemma rho_L1 (n m : ℕ) : (∫ x, ‖rho n m x‖) = 1 := by
  calc
    _ = ∫ x : Eucl n, (bump m).normed volume x := by
      apply integral_congr_ae
      filter_upwards with x
      exact (Complex.norm_real _).trans (abs_of_nonneg ((bump m).nonneg_normed x))
    _ = _ := (bump (n := n) m).integral_normed

lemma rho_symbol (n : ℕ) (ξ : Eucl n) :
    Tendsto (fun m => (𝓕 (rho n m)) ξ) atTop (𝓝 1) := by
  have hc : Continuous (fun x : Eucl n => Complex.exp ((↑(-2 * Real.pi * inner ℝ x ξ) : ℂ) * Complex.I)) := by
    fun_prop
  simpa [Real.fourier_eq', smul_eq_mul, mul_comm] using rho_delta n _ hc

lemma norm_sq_lp {n : ℕ} (f : L2 n) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  simp [← Complex.ofReal_pow]

lemma approx_mul {n : ℕ} (a : ℕ → Eucl n → ℂ) (ha : ∀ x, Tendsto (fun m => a m x) atTop (𝓝 1))
    (hb : ∀ m x, ‖a m x‖ ≤ 1) (f : L2 n) (u : ℕ → L2 n)
    (hu : ∀ m, u m =ᵐ[volume] fun x => a m x * f x) : Tendsto u atTop (𝓝 f) := by
  have H : ∀ᵐ x ∂(volume : Measure (Eucl n)), ∀ m, (u m - f) x = (a m x - 1) * f x := by
    apply ae_all_iff.2
    intro m
    filter_upwards [hu m, Lp.coeFn_sub (u m) f] with x h₁ h₂
    rw [h₂, Pi.sub_apply, h₁, sub_mul, one_mul]
  have hI : Tendsto (fun m => ∫ x, ‖(u m - f) x‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Integrable (fun x : Eucl n => 4 * ‖f x‖ ^ 2) :=
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).const_mul 4
    have h1 (m : ℕ) : AEStronglyMeasurable (fun x => ‖(u m - f) x‖ ^ 2) volume :=
      (Lp.aestronglyMeasurable (u m - f)).norm.pow 2
    have h2 (m : ℕ) : ∀ᵐ x ∂(volume : Measure (Eucl n)), ‖‖(u m - f) x‖ ^ 2‖ ≤ 4 * ‖f x‖ ^ 2 := by
      filter_upwards [H] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), hx m, norm_mul, mul_pow]
      have hs : ‖a m x - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hb m x])
      calc
        _ ≤ (2 : ℝ)^2 * ‖f x‖ ^ 2 := by gcongr
        _ = _ := by ring
    have h3 : ∀ᵐ x ∂(volume : Measure (Eucl n)), Tendsto (fun m => ‖(u m - f) x‖ ^ 2) atTop (𝓝 0) := by
      filter_upwards [H] with x hx
      simp_rw [hx]
      simpa using (((ha x).sub (tendsto_const_nhds (x := (1 : ℂ)))).mul_const (f x)).norm.pow 2
    simpa using tendsto_integral_of_dominated_convergence _ h1 h0 h2 h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← norm_sq_lp] at hI
  have ht := (Real.continuous_sqrt.tendsto 0).comp hI
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using ht

set_option maxHeartbeats 2000000 in
lemma diagonal {n : ℕ} (A : ℕ → L2 n →L[ℂ] L2 n)
    (K : ℕ → ℕ → Submodule ℂ (L2 n)) (hc : ∀ m j, IsClosed (K m j : Set (L2 n)))
    (hA : ∀ f, Tendsto (fun m => A m f) atTop (𝓝 f))
    (hK : ∀ m f, Tendsto (fun j => project (K m j) (hc m j) (A m f)) atTop (𝓝 0)) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ f, Tendsto (fun j => project (K (b j) j) (hc (b j) j) f) atTop (𝓝 0) := by
  classical
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (L2 n)
  let ε (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) := eps_tendsto
  have H (m : ℕ) : ∃ N : ℕ, ∀ j ≥ N, ∀ r : Fin (m+1),
      ‖project (K m j) (hc m j) (A m (q r))‖ < ε m := by
    apply eventually_atTop.1
    apply eventually_all.2
    intro r
    have hr : 0 < ε m := by dsimp [ε]; positivity
    simpa [dist_zero_right] using (Metric.tendsto_nhds.1 (hK m (q r))) _ hr
  choose N hN using H
  let b (j : ℕ) := Nat.findGreatest (fun m => N m ≤ j) j
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (max m (N m))] with j hj
    exact Nat.le_findGreatest ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj)
  refine ⟨b, hb, fun f => ?_⟩
  let P (j : ℕ) : L2 n →L[ℂ] L2 n :=
    letI : CompleteSpace ↥(K (b j) j) := (hc (b j) j).completeSpace_coe
    (K (b j) j).starProjection
  have hP (j : ℕ) (z : L2 n) : ‖P j z‖ ≤ ‖z‖ := by
    letI : CompleteSpace ↥(K (b j) j) := (hc (b j) j).completeSpace_coe
    exact Submodule.norm_starProjection_apply_le _ _
  have hsplit (j : ℕ) (x y : L2 n) : ‖P j x‖ ≤ ‖x-y‖ + ‖P j y‖ := by
    calc
      _ = ‖P j (x-y) + P j y‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖P j (x-y)‖ + ‖P j y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left (hP j (x-y)) _
  change Tendsto (fun j => P j f) atTop (𝓝 0)
  apply Metric.tendsto_nhds.2
  intro δ hδ
  obtain ⟨r, hr⟩ := Metric.denseRange_iff.1 hq f (δ/3) (by positivity)
  have htA := Metric.tendsto_nhds.1 ((hA (q r)).comp hb) (δ/3) (by positivity)
  have htε := Metric.tendsto_nhds.1 (hε.comp hb) (δ/3) (by positivity)
  filter_upwards [htA, htε, (tendsto_atTop.1 hb) r, eventually_ge_atTop (N 0)] with j hjA hjε hjr hj0
  have hNj : N (b j) ≤ j := Nat.findGreatest_spec (P := fun m => N m ≤ j) (Nat.zero_le j) hj0
  have hsmall := hN (b j) j hNj ⟨r, Nat.lt_succ_of_le hjr⟩
  have H1 := hsplit j f (q r)
  have H2 := hsplit j (q r) (A (b j) (q r))
  change ‖P j (A (b j) (q r))‖ < ε (b j) at hsmall
  rw [dist_zero_right] at hjε ⊢
  change ‖ε (b j)‖ < δ / 3 at hjε
  rw [Real.norm_of_nonneg (by dsimp [ε]; positivity)] at hjε
  rw [dist_eq_norm'] at hjA
  change ‖q r - A (b j) (q r)‖ < δ / 3 at hjA
  rw [dist_eq_norm] at hr
  linarith

noncomputable def symb (n m : ℕ) : SchwartzMap (Eucl n) ℂ :=
  𝓕 ((rho_compact n m).toSchwartzMap (rho_smooth n m))

lemma symb_eq (n m : ℕ) (x : Eucl n) : symb n m x = (𝓕 (rho n m)) x := by
  rw [symb, SchwartzMap.fourier_coe]
  rfl

lemma symb_bound (n m : ℕ) (x : Eucl n) : ‖symb n m x‖ ≤ 1 := by
  rw [symb_eq, ← rho_L1 n m, Real.fourier_eq']
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with y
  simp [smul_eq_mul, Complex.norm_exp, Complex.mul_re]

noncomputable def F (n : ℕ) : L2 n ≃ₗᵢ[ℂ] L2 n := Lp.fourierTransformₗᵢ (Eucl n) ℂ

noncomputable def opA (n m : ℕ) : L2 n →L[ℂ] L2 n :=
  (F n).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((mult (symb n m) (symb n m).continuous 1 (symb_bound n m)).comp (F n).toLinearIsometry.toContinuousLinearMap)

lemma opA_ae (n m : ℕ) (f : L2 n) :
    (𝓕 (opA n m f) : L2 n) =ᵐ[volume] fun x => symb n m x * (𝓕 f : L2 n) x := by
  change F n ((F n).symm (mult (symb n m) (symb n m).continuous 1 (symb_bound n m) (F n f))) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact mult_ae _ _ _ _ _

lemma opA_tendsto (n : ℕ) (f : L2 n) : Tendsto (fun m => opA n m f) atTop (𝓝 f) := by
  have H : Tendsto (fun m => F n (opA n m f)) atTop (𝓝 (F n f)) :=
    approx_mul (fun m x => symb n m x) (fun x => by simpa only [symb_eq] using rho_symbol n x)
      (symb_bound n) (F n f) _ (opA_ae n · f)
  have hh := ((F n).symm.continuous.tendsto (F n f)).comp H
  simpa [Function.comp_def] using hh

noncomputable def ev (n m : ℕ) : Eucl n → L2 n →L[ℂ] ℂ :=
  evalM (rho n m) (rho_smooth n m).continuous (rho_compact n m)

lemma opA_rep (n m : ℕ) (f : L2 n) : IsContinuousRepresentative (mollify (rho n m) f) (opA n m f) :=
  rep_of_dense _ (rho_smooth n m).continuous (rho_compact n m) _ (ev n m)
    (evalM_apply _ _ _) (rep_schwartz _ _ _ _ (opA_ae n m)) f

lemma ev_rep (n m : ℕ) (f : L2 n) : IsContinuousRepresentative (fun x => ev n m x f) (opA n m f) := by
  have hfun : (fun x => ev n m x f) = mollify (rho n m) f :=
    funext fun x => evalM_apply _ (rho_smooth n m).continuous (rho_compact n m) x f
  rw [hfun]
  exact opA_rep n m f

set_option maxHeartbeats 2000000 in
lemma exists_pair (n m : ℕ) (s : ℝ) : ∃ J : L2 n →L[ℂ] (L2 n × L2 n),
    (∀ f, (J f).1 = opA n m f) ∧ ∀ f, J f ∈ sobolevGraph n s := by
  obtain ⟨C, hC⟩ := schwartz_bound s (symb n m)
  let B := mult (fun x => weight s x * symb n m x)
    ((continuous_weight s).mul (symb n m).continuous) C hC
  refine ⟨(opA n m).prod (B.comp (F n).toLinearIsometry.toContinuousLinearMap), fun _ => rfl, fun f => ?_⟩
  change (fun x => weight s x * (𝓕 (opA n m f) : L2 n) x) =ᵐ[volume] B (F n f)
  filter_upwards [opA_ae n m f, mult_ae _ _ _ _ (F n f)] with x hx hx'
  change B (F n f) x = (weight s x * symb n m x) * (𝓕 f : L2 n) x at hx'
  rw [hx, hx', mul_assoc]

end OMA.Moll478101

open OMA.Moll478101

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_478101.main := by
  intro n hn s hs
  classical
  let K (m j : ℕ) := sampleK (ev n m) j
  have hc : ∀ m j, IsClosed (K m j : Set (L2 n)) := fun m j => closed_sampleK _ j
  have H (m : ℕ) (f : L2 n) : Tendsto (fun j => project (K m j) (hc m j) (opA n m f)) atTop (𝓝 0) := by
    apply proj_decreasing _ _ _ _ _
    · intro i j hij g hg
      apply (mem_sampleK _ _ _).2
      intro x hx
      exact (mem_sampleK _ _ _).1 hg x (lat_mono n (Nat.succ_le_succ hij) hx)
    · change opA n m f ∈ (⨅ j, sampleK (ev n m) j)ᗮ
      rw [sample_ker _ _ (ev_rep n m)]
      exact image_ortho _ _ (opA_ae n m) f
  obtain ⟨b, hb, hproj⟩ := diagonal (opA n) K hc (opA_tendsto n) H
  choose J hJ hG using fun m => exists_pair n m s
  refine ⟨fun j => rho n (b j), fun j => J (b j), fun j => K (b j) j, fun j => hc (b j) j,
    fun j => ⟨rho_smooth n _, rho_compact n _⟩, ?_, ?_, ?_, hproj⟩
  · intro φ hφ _
    exact (rho_delta n φ hφ.continuous).comp hb
  · intro j f
    refine ⟨hG (b j) f, ?_⟩
    rw [hJ]
    exact opA_rep n (b j) f
  · intro j f
    change f ∈ sampleK (ev n (b j)) j ↔ J (b j) f ∈ vanishingSpace n s (j+1)
    rw [mem_sampleK]
    have he : IsContinuousRepresentative (fun x => ev n (b j) x f) ((J (b j) f).1) := by
      rw [hJ]
      exact ev_rep n (b j) f
    constructor
    · intro h
      exact ⟨hG (b j) f, _, he, h⟩
    · rintro ⟨_, g, hg, hz⟩
      have hEq := Measure.eq_of_ae_eq (he.2.trans hg.2.symm) he.1 hg.1
      intro x hx
      exact (congrFun hEq x).trans (hz x hx)
