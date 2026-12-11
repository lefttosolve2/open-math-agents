import OMAReductions.R_arxiv_2011_07244_R1_H2_R1


/-!
We construct a bounded, normalized first p-eigenfunction by variational
compactness and polarization. The weak eigenfunction equation, positivity,
and Picone comparison imply order under all six perpendicular-bisector
reflections on their common side patches.
-/

section

open Set Metric MeasureTheory Filter

open scoped Topology

namespace BlaschkeLebesgue.GroundStateConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

noncomputable def deficit (p : ℝ) (u v : E) : ℝ :=
  (‖u‖^p+‖v‖^p)/2-‖(1/2:ℝ) • (u+v)‖^p

theorem deficit_pos {p : ℝ} (hp : 1 < p) {u v : E} (hne : u ≠ v) : 0 < deficit p u v := by
  have hp0 : 0 < p := by linarith
  unfold deficit
  apply sub_pos.mpr
  by_cases he : ‖u‖=‖v‖
  · have hm := Real.rpow_lt_rpow (norm_nonneg _) ((norm_midpoint_lt_iff he).mpr hne) hp0
    rw [← he]
    linarith
  · have hs := (strictConvexOn_rpow hp).2 (norm_nonneg u) (norm_nonneg v) he
      (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (1/2:ℝ)) (by norm_num)
    simp only [smul_eq_mul] at hs
    apply lt_of_le_of_lt _ (show ((1/2:ℝ)*‖u‖+(1/2:ℝ)*‖v‖)^p < (‖u‖^p+‖v‖^p)/2 by linarith)
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp0.le
    rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [norm_add_le u v]

theorem deficit_nonneg {p : ℝ} (hp : 1 < p) (u v : E) : 0 ≤ deficit p u v := by
  by_cases he : u=v
  · subst v
    have e : (1/2:ℝ) • (u+u)=u := by module
    simp only [deficit,e]
    linarith
  exact (deficit_pos hp he).le

omit [StrictConvexSpace ℝ E] in
theorem deficit_smul {p r : ℝ} (hr : 0 ≤ r) (u v : E) :
    deficit p (r • u) (r • v) = r^p*deficit p u v := by
  simp only [deficit, ← smul_add, smul_comm (1/2:ℝ) r, norm_smul_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg _)]
  ring

theorem difference_control [ProperSpace E] {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : E,
      ‖u-v‖^p ≤ ε*(‖u‖^p+‖v‖^p) + C*deficit p u v := by
  have hp0 : 0 < p := by linarith
  let S := {z : E × E | z.1 ∈ closedBall 0 1 ∧ z.2 ∈ closedBall 0 1 ∧ ε ≤ ‖z.1-z.2‖^p}
  have sc : IsCompact S := by
    have hc := (isCompact_closedBall (0:E) 1).prod (isCompact_closedBall (0:E) 1)
    have hcl : IsClosed {z : E × E | ε ≤ ‖z.1-z.2‖^p} := isClosed_le continuous_const
      ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ => Or.inr hp0.le)
    exact (hc.inter_right hcl).of_isClosed_subset
      (isClosed_closedBall.preimage continuous_fst |>.inter
       ((isClosed_closedBall.preimage continuous_snd).inter hcl)) (by intro x hx; exact ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩)
  have hunit : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖u-v‖^p ≤ ε + C*deficit p u v := by
    by_cases hne : S.Nonempty
    · have hdcont : Continuous (fun z : E × E => deficit p z.1 z.2) := by
        unfold deficit
        fun_prop (disch := first | exact hp0.le | exact Or.inr hp0.le)
      obtain ⟨z,hz,hm⟩ := sc.exists_isMinOn hne hdcont.continuousOn
      have hn : z.1 ≠ z.2 := by
        intro he
        have hb := hz.2.2
        simp [he,Real.zero_rpow hp0.ne'] at hb
        linarith
      let d := deficit p z.1 z.2
      have hd : 0 < d := deficit_pos hp hn
      let C := (2:ℝ)^p/d
      have hC : 0 ≤ C := by dsimp [C]; positivity
      refine ⟨C,hC,fun u v hu hv => ?_⟩
      by_cases h : ε ≤ ‖u-v‖^p
      · have hmem : (u,v) ∈ S := ⟨by simpa using hu,by simpa using hv,h⟩
        have hmin : d ≤ deficit p u v := hm hmem
        have hdist : ‖u-v‖^p ≤ (2:ℝ)^p := Real.rpow_le_rpow (norm_nonneg _) (by
          linarith [norm_sub_le u v]) hp0.le
        have hprod := mul_le_mul_of_nonneg_left hmin hC
        have he : C*d=(2:ℝ)^p := div_mul_cancel₀ _ hd.ne'
        linarith
      · linarith [mul_nonneg hC (deficit_nonneg hp u v)]
    · refine ⟨0,le_rfl,fun u v hu hv => ?_⟩
      simp only [zero_mul,add_zero]
      by_contra! h
      exact hne ⟨(u,v),by simpa using hu,by simpa using hv,h.le⟩
  obtain ⟨C,hC,huv⟩ := hunit
  refine ⟨C,hC,fun u v => ?_⟩
  let R := max ‖u‖ ‖v‖
  have hu : ‖u‖ ≤ R := le_max_left _ _
  have hv : ‖v‖ ≤ R := le_max_right _ _
  have hRn : 0 ≤ R := (norm_nonneg _).trans hu
  by_cases hR : R=0
  · have uh : u=0 := norm_eq_zero.mp (by linarith [norm_nonneg u])
    have vh : v=0 := norm_eq_zero.mp (by linarith [norm_nonneg v])
    simp [uh,vh,deficit,Real.zero_rpow hp0.ne']
  have hr : 0 < R := lt_of_le_of_ne hRn (Ne.symm hR)
  have hscale (x : E) (hx : ‖x‖ ≤ R) : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hRn), ← div_eq_inv_mul, div_le_one hr]
    exact hx
  have hn := huv (R⁻¹ • u) (R⁻¹ • v) (hscale u hu) (hscale v hv)
  have hn' := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hRn p)
  rw [← smul_sub,norm_smul_of_nonneg (inv_nonneg.mpr hRn),Real.mul_rpow (inv_nonneg.mpr hRn) (norm_nonneg _),
    deficit_smul (inv_nonneg.mpr hRn),Real.inv_rpow hRn] at hn'
  have hcancel : R^p*(R^p)⁻¹=1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hr p).ne'
  have hsum : R^p ≤ ‖u‖^p+‖v‖^p := by
    rcases le_total ‖u‖ ‖v‖ with h | h
    · simp only [R,max_eq_right h]; linarith [Real.rpow_nonneg (norm_nonneg u) p]
    · simp only [R,max_eq_left h]; linarith [Real.rpow_nonneg (norm_nonneg v) p]
  calc
    _ = R^p*((R^p)⁻¹*‖u-v‖^p) := by rw [← mul_assoc,hcancel,one_mul]
    _ ≤ R^p*(ε+C*((R^p)⁻¹*deficit p u v)) := hn'
    _ = ε*R^p+C*deficit p u v := by
      linear_combination C*deficit p u v*hcancel
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hsum hε.le]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

noncomputable def energy (p : ℝ) (μ : Measure X) (u : X → E) : ℝ :=
  ∫ x, ‖u x‖^p ∂μ

omit [StrictConvexSpace ℝ E] [NormedSpace ℝ E] in
theorem energy_integrable {p : ℝ} (hp : 0 < p) {f : X → E}
    (hf : MemLp f (ENNReal.ofReal p) μ) : Integrable (fun x => ‖f x‖^p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow
    (by simp [hp]) (by simp)

omit [StrictConvexSpace ℝ E] [NormedSpace ℝ E] in
theorem lpNorm_power {p : ℝ} (hp : 0 < p) {f : X → E}
    (hf : AEStronglyMeasurable f μ) : lpNorm f (ENNReal.ofReal p) μ ^ p = energy p μ f := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) (by simp) hf,
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_mul (integral_nonneg fun x =>
    Real.rpow_nonneg (norm_nonneg (f x)) p), inv_mul_cancel₀ hp.ne',Real.rpow_one,energy]

theorem integrated_difference_control [ProperSpace E] {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : X → E, MemLp f (ENNReal.ofReal p) μ →
    MemLp g (ENNReal.ofReal p) μ →
    energy p μ (f-g) ≤ ε*(energy p μ f+energy p μ g) +
      C*((energy p μ f+energy p μ g)/2-energy p μ ((1/2:ℝ) • (f+g))) := by
  obtain ⟨C,hC,h⟩ := difference_control (E := E) hp hε
  refine ⟨C,hC,fun f g hf hg => ?_⟩
  have hp0 : 0 < p := by linarith
  have fi := energy_integrable hp0 hf
  have gi := energy_integrable hp0 hg
  have mi := energy_integrable hp0 ((hf.add hg).const_smul (1/2:ℝ))
  let F (x : X) := ‖f x‖^p + ‖g x‖^p
  let M (x : X) := ‖(1/2:ℝ) • (f x+g x)‖^p
  have hiF : Integrable F μ := fi.add gi
  have hiM : Integrable M μ := mi
  have hd : Integrable (fun x => F x/2-M x) μ := (hiF.div_const _).sub hiM
  have hi := integral_mono (energy_integrable hp0 (hf.sub hg))
    ((hiF.const_mul ε).add (hd.const_mul C)) (fun x => h (f x) (g x))
  change energy p μ (f-g) ≤ ∫ x, ε*F x+C*(F x/2-M x) ∂μ at hi
  rw [integral_add (hiF.const_mul _) (hd.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub (hiF.div_const _) hiM,integral_div] at hi
  have hF : (∫ x, F x ∂μ) = energy p μ f+energy p μ g := integral_add fi gi
  rwa [hF] at hi

theorem gradients_cauchy [ProperSpace E] {p B : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (G : ℕ → X → E) (hm : ∀ n, MemLp (G n) (ENNReal.ofReal p) μ)
    (hb : ∀ n, energy p μ (G n) ≤ B)
    (hgap : Tendsto (fun ij : ℕ × ℕ =>
      (energy p μ (G ij.1)+energy p μ (G ij.2))/2 -
      energy p μ ((1/2:ℝ) • (G ij.1+G ij.2))) atTop (𝓝 0)) :
    CauchySeq (fun n => (hm n).toLp (G n)) := by
  have hp0 : 0 < p := by linarith
  have hB : 0 ≤ B := le_trans (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (hb 0)
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  let δ := ε^p/(4*(B+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hcontrol⟩ := integrated_difference_control (μ := μ) (E := E) hp hd
  have hlim := hgap.const_mul C
  simp only [mul_zero] at hlim
  have hev := hlim.eventually_lt_const (show (0:ℝ)< ε^p/2 by positivity)
  obtain ⟨ij,hij⟩ := eventually_atTop.mp hev
  refine ⟨max ij.1 ij.2, fun m hm' n hn' => ?_⟩
  have hmn := hij (m,n) ⟨(le_max_left ..).trans hm',(le_max_right ..).trans hn'⟩
  have hctrl := hcontrol (G m) (G n) (hm m) (hm n)
  have hδ : δ*(4*(B+1))=ε^p := div_mul_cancel₀ _ (by positivity)
  have heps : energy p μ (G m-G n) < ε^p := by
    dsimp at hmn
    nlinarith only [hctrl,hmn,hδ,hd,mul_le_mul_of_nonneg_left (add_le_add (hb m) (hb n)) hd.le]
  have hn := (Real.rpow_lt_rpow_iff (lpNorm_nonneg (f := G m-G n)) he.le hp0).mp
    ((lpNorm_power hp0 ((hm m).sub (hm n)).1).trans_lt heps)
  simpa only [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp,
    toReal_eLpNorm ((hm m).sub (hm n)).1] using hn

end BlaschkeLebesgue.GroundStateConvexity

end

section

open Set Metric MeasureTheory

open scoped ContDiff

open OMA.S_arxiv_2011_07244

open OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.Caps

theorem rigid_measurePreserving (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    MeasurePreserving e volume volume := by
  have he : (e : Plane → Plane) = (fun x => x + e 0) ∘ e.linearIsometryEquiv := by
    funext x
    simpa using e.map_vadd (0 : Plane) x
  rw [he]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

theorem rigid_fderiv_norm (e : Plane ≃ᵃⁱ[ℝ] Plane) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Plane) :
    ‖fderiv ℝ (f ∘ e) x‖ = ‖fderiv ℝ f (e x)‖ := by
  have he : HasFDerivAt (e : Plane → Plane) (e.linearIsometryEquiv : Plane →L[ℝ] Plane) x :=
    e.toAffineIsometry.toContinuousAffineMap.hasFDerivAt
  rw [((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x he).fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

def capBody (c : Plane) (r : ℝ) (a : Fin 3 → Plane) : Set Plane :=
  ⋃ i : Fin 3, {x | ∀ z : Plane, closedBall c r ⊆ closedBall z 1 →
    a i ∈ closedBall z 1 → x ∈ closedBall z 1}

end BlaschkeLebesgue.Caps

end

section

open Set Metric Filter MeasureTheory

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.MinimizingTrials

theorem eigenvalue_mul_mass {K : Set Plane} (hK : IsCompact K) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ interior K) {p : ℝ} (hp : 0 < p) :
    firstEigenvalue K p * energy p volume f ≤ energy p volume (fderiv ℝ f) := by
  by_cases hz : f = 0
  · simp [hz, energy, Real.zero_rpow hp.ne']
  have hmass := smoothRayleigh_den_pos hf (hK.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)) hz hp
  have hl : firstEigenvalue K p ≤ energy p volume (fderiv ℝ f) / energy p volume f := by
    apply csInf_le
    · refine ⟨0,fun _ ⟨g,_,_,_,hq⟩ => ?_⟩
      rw [hq]
      exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    · refine ⟨f,hz,hf,hs,?_⟩
      simp [energy,Real.norm_eq_abs]
  apply (le_div_iff₀ _).mp hl
  simpa [energy,Real.norm_eq_abs] using hmass

end BlaschkeLebesgue.MinimizingTrials

end

section

open Set Function MeasureTheory ContinuousLinearMap Metric Filter

open scoped ContDiff Convolution Topology Pointwise NNReal

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.TrialMollification

noncomputable def smooth (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) : Plane → ℝ :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] u

lemma contDiff_smooth (φ : ContDiffBump (0 : Plane)) {u : Plane → ℝ} (hu : Continuous u) :
    ContDiff ℝ ∞ (smooth φ u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hu.locallyIntegrable

theorem tsupport_smooth_subset (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) :
    tsupport (smooth φ u) ⊆ cthickening φ.rOut (tsupport u) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  obtain ⟨t, ht, y, hy, hsum⟩ := support_convolution_subset (L := lsmul ℝ ℝ) hx
  rw [φ.support_normed_eq] at ht
  apply mem_cthickening_of_dist_le x y _ _ (subset_closure hy)
  have hnorm : ‖t‖ < φ.rOut := by simpa [mem_ball] using ht
  simpa [← hsum, dist_eq_norm] using hnorm.le

theorem lipschitz_smooth (φ : ContDiffBump (0 : Plane)) {u : Plane → ℝ} {C : ℝ≥0}
    (h : LipschitzWith C u) : LipschitzWith C (smooth φ u) := by
  have hint : ConvolutionExists (φ.normed volume) u (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.integrable_normed.locallyIntegrable h.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq, smooth, convolution_def, convolution_def, ← integral_sub (hint x) (hint y)]
  calc
    _ ≤ ∫ t, |((lsmul ℝ ℝ) (φ.normed volume t)) (u (x-t)) -
        ((lsmul ℝ ℝ) (φ.normed volume t)) (u (y-t))| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume) (fun t => (lsmul ℝ ℝ (φ.normed volume t)) (u (x-t)) -
          (lsmul ℝ ℝ (φ.normed volume t)) (u (y-t)))
    _ ≤ ∫ t, φ.normed volume t * (C * dist x y) := by
      apply integral_mono ((hint x).sub (hint y)).norm (φ.integrable_normed.mul_const _)
      intro t
      change |φ.normed volume t * u (x-t) - φ.normed volume t * u (y-t)| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa [Real.dist_eq] using h.dist_le_mul (x-t) (y-t)
    _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]

lemma smooth_eventuallyEq {φ : ContDiffBump (0 : Plane)} {f g : Plane → ℝ} {x : Plane}
    {r : ℝ} (he : EqOn f g (ball x r)) (hr : φ.rOut < r) :
    smooth φ f =ᶠ[𝓝 x] smooth φ g := by
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hr)] with y hy
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ support (φ.normed volume)
  · rw [φ.support_normed_eq] at ht
    have hb : y-t ∈ ball x r := by
      apply (dist_triangle (y-t) y x).trans_lt
      have hd : dist (y - t) y = dist t 0 := by simp [dist_eq_norm]
      rw [hd]
      exact (add_lt_add ht hy).trans_eq (by ring)
    rw [he hb]
  · simp [notMem_support.mp ht]

theorem tendsto_fderiv_smooth {φ : ℕ → ContDiffBump (0 : Plane)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) {f g : Plane → ℝ} {x : Plane}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (he : f =ᶠ[𝓝 x] g) :
    Tendsto (fun n => fderiv ℝ (smooth (φ n) f) x) atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  rw [he.fderiv_eq]
  apply Tendsto.congr' _ (ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := volume) hφ (hg.continuous_fderiv one_ne_zero) x)
  filter_upwards [hφ.eventually_lt_const hr] with n hn
  rw [(smooth_eventuallyEq hball hn).fderiv_eq]
  have hd := (hc.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
    (φ n).integrable_normed.locallyIntegrable hg x).fderiv
  exact hd.symm

private noncomputable def kernel (n : ℕ) : ContDiffBump (0 : Plane) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private lemma kernel_tendsto : Tendsto (fun n => (kernel n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma kernel_le_one (n : ℕ) : (kernel n).rOut ≤ 1 := by
  change 1 / ((n : ℝ) + 1) ≤ 1
  apply (div_le_iff₀ (by positivity)).mpr
  simp

private lemma compact_tendsto_integral_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → Plane → E} {g : Plane → E} {k : Set Plane} (hk : IsCompact k)
    (hf : ∀ n, Continuous (f n)) (ht : ∀ n, tsupport (f n) ⊆ k)
    {M p : ℝ} (hp : 0 < p) (hbound : ∀ n x, ‖f n x‖ ≤ M)
    (hlim : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ p) atTop (𝓝 (∫ x, ‖g x‖ ^ p)) := by
  classical
  apply tendsto_integral_of_dominated_convergence (k.indicator (fun _ => M ^ p))
  · exact fun n => ((hf n).norm.rpow_const fun _ => Or.inr hp.le).aestronglyMeasurable
  · exact (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hx : x ∈ k
    · rw [indicator_of_mem hx]
      exact Real.rpow_le_rpow (norm_nonneg _) (hbound n x) hp.le
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (ht n h)),
        norm_zero, Real.zero_rpow hp.ne']
  · filter_upwards [hlim] with x hx
    exact hx.norm.rpow_const (Or.inr hp.le)

theorem eigenvalue_le_piecewise_quotient {K : Set Plane} {u : Plane → ℝ} {C : ℝ≥0}
    (hlip : LipschitzWith C u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ interior K)
    (hne : u ≠ 0) (hpiece : ∀ᵐ x, ∃ g : Plane → ℝ, ContDiff ℝ 1 g ∧
      HasCompactSupport g ∧ u =ᶠ[𝓝 x] g) {p : ℝ} (hp : 0 < p) :
    firstEigenvalue K p ≤ (∫ x, ‖fderiv ℝ u x‖ ^ p) / (∫ x, |u x| ^ p) := by
  let w := fun n => smooth (kernel n) u
  let k := cthickening 1 (tsupport u)
  have hk : IsCompact k := hc.isCompact.cthickening
  have hts (n) : tsupport (w n) ⊆ k :=
    (tsupport_smooth_subset _ _).trans (cthickening_mono (kernel_le_one n) _)
  have hsm (n) : ContDiff ℝ ∞ (w n) := contDiff_smooth _ hlip.continuous
  have henergy : Tendsto (fun n => ∫ x, ‖fderiv ℝ (w n) x‖ ^ p) atTop
      (𝓝 (∫ x, ‖fderiv ℝ u x‖ ^ p)) := by
    apply compact_tendsto_integral_pow hk (fun n => (hsm n).continuous_fderiv (by simp))
      (fun n => (tsupport_fderiv_subset ℝ).trans (hts n)) hp
      (fun n x => norm_fderiv_le_of_lipschitz ℝ (lipschitz_smooth (kernel n) hlip))
    filter_upwards [hpiece] with x hx
    obtain ⟨g, hg, hgk, he⟩ := hx
    exact tendsto_fderiv_smooth kernel_tendsto hg hgk he
  have hmass : Tendsto (fun n => ∫ x, |w n x| ^ p) atTop (𝓝 (∫ x, |u x| ^ p)) := by
    obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hlip.continuous.continuousOn
    have hb (x) : ‖u x‖ ≤ max M 0 := by
      by_cases hx : x ∈ tsupport u
      · exact (hM x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
        exact le_max_right _ _
    apply compact_tendsto_integral_pow hk (fun n => (hsm n).continuous) hts hp
      (M := max M 0)
    · intro n x
      simpa [w, smooth] using dist_convolution_le (le_max_right M 0)
        ((kernel n).support_normed_eq (μ := volume)).subset (kernel n).nonneg_normed
        (kernel n).integral_normed hlip.continuous.aestronglyMeasurable
        (x₀ := x) (z₀ := 0) (fun y _ => by simpa using hb y)
    · exact Eventually.of_forall
        (ContDiffBump.convolution_tendsto_right_of_continuous kernel_tendsto hlip.continuous)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change u x ≠ 0 at hx
  have hpos : 0 < ∫ y, |u y| ^ p :=
    (hlip.continuous.abs.rpow_const (fun _ => Or.inr hp.le)
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero (hc.abs.rpow_const hp.ne')
        (fun y => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (abs_pos.mpr hx) p).ne'
  obtain ⟨δ, hδ, hδs⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_interior hs
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (henergy.div hmass hpos.ne') ?_
  filter_upwards [kernel_tendsto.eventually_lt_const hδ, hmass.eventually_const_lt hpos] with n hn hpositive
  unfold firstEigenvalue
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨v, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  · refine ⟨w n, ?_, hsm n, (tsupport_smooth_subset _ _).trans ((cthickening_mono hn.le _).trans hδs), rfl⟩
    intro he
    simp [he, Real.zero_rpow hp.ne'] at hpositive

end BlaschkeLebesgue.TrialMollification

end

section

open Set Function Metric Filter MeasureTheory Topology

open scoped ContDiff NNReal RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.ShapeVariation

structure Deformation where
  map : Plane ≃ₜ Plane
  inverseLip : ∃ C, LipschitzWith C map.symm
  regular : Set Plane
  isOpen_regular : IsOpen regular
  regular_ae : ∀ᵐ x : Plane, x ∈ regular
  image_regular_ae : ∀ᵐ y : Plane, y ∈ map '' regular
  smoothOn : ContDiffOn ℝ 1 map regular
  inverseSmoothOn : ContDiffOn ℝ 1 map.symm (map '' regular)

theorem local_compact_extension {w : Plane → ℝ} {G : Set Plane} (hG : IsOpen G)
    (hw : ContDiffOn ℝ 1 w G) {x : Plane} (hx : x ∈ G) :
    ∃ g : Plane → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ w =ᶠ[𝓝 x] g := by
  obtain ⟨d,hd,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hx)
  let bump : ContDiffBump x := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  let g := fun y => bump y * w y
  have hsupport : tsupport bump ⊆ G := by rw [bump.tsupport_eq]; exact hball
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun y => ?_), bump.hasCompactSupport.mul_right, ?_⟩
  · by_cases hy : y ∈ tsupport bump
    · exact bump.contDiffAt.mul ((hw y (hsupport hy)).contDiffAt (hG.mem_nhds (hsupport hy)))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_tsupport _ |>.isOpen_compl.mem_nhds hy] with z hz
      simp [g, image_eq_zero_of_notMem_tsupport hz]
  · filter_upwards [ball_mem_nhds x bump.rIn_pos] with z hz
    simp [g,bump.one_of_mem_closedBall (ball_subset_closedBall hz)]

namespace Deformation

noncomputable def jac (T : Deformation) (x : Plane) : ℝ := |(fderiv ℝ T.map x).det|

noncomputable def transportedQuotient (T : Deformation) (f : Plane → ℝ) (p : ℝ) : ℝ :=
  (∫ x, T.jac x * ‖(fderiv ℝ f x).comp (fderiv ℝ T.map.symm (T.map x))‖^p) /
    (∫ x, T.jac x * |f x|^p)

theorem change_variables (T : Deformation) (g : Plane → ℝ) :
    (∫ y, g y) = ∫ x, T.jac x * g (T.map x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume T.isOpen_regular.measurableSet
    (fun x hx => ((T.smoothOn x hx).contDiffAt (T.isOpen_regular.mem_nhds hx)).differentiableAt_one.hasFDerivAt.hasFDerivWithinAt)
    T.map.injective.injOn g
  simpa only [Measure.restrict_eq_self_of_ae_mem T.regular_ae,
    Measure.restrict_eq_self_of_ae_mem T.image_regular_ae, smul_eq_mul, jac] using h

theorem pullback_quotient (T : Deformation) (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (p : ℝ) :
    (∫ y, ‖fderiv ℝ (f ∘ T.map.symm) y‖^p) / (∫ y, |(f ∘ T.map.symm) y|^p) =
      T.transportedQuotient f p := by
  rw [T.change_variables (fun y => ‖fderiv ℝ (f ∘ T.map.symm) y‖^p),
    T.change_variables (fun y => |(f ∘ T.map.symm) y|^p)]
  unfold transportedQuotient
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [T.regular_ae] with x hx
  have hy : T.map x ∈ T.map '' T.regular := mem_image_of_mem _ hx
  have hyopen := T.map.isOpenMap _ T.isOpen_regular
  have hInv := ((T.inverseSmoothOn _ hy).contDiffAt (hyopen.mem_nhds hy)).differentiableAt_one
  rw [fderiv_comp _ ((hf.differentiable (by simp)).differentiableAt) hInv,
    Homeomorph.symm_apply_apply]

theorem eigenvalue_le_transportedQuotient (T : Deformation) {K : Set Plane}
    (hK : IsCompact K) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hne : f ≠ 0)
    (hs : tsupport f ⊆ interior K) {p : ℝ} (hp : 0 < p) :
    firstEigenvalue (T.map '' K) p ≤ T.transportedQuotient f p := by
  have hc := hK.of_isClosed_subset (isClosed_tsupport f) (hs.trans interior_subset)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  obtain ⟨D,hD⟩ := T.inverseLip
  have hts : tsupport (f ∘ T.map.symm) = T.map '' tsupport f := by
    rw [tsupport_comp_eq_preimage, T.map.image_eq_preimage_symm]
  have hcs : HasCompactSupport (f ∘ T.map.symm) := by
    change IsCompact (tsupport _)
    rw [hts]
    exact hc.image T.map.continuous
  have hspace : tsupport (f ∘ T.map.symm) ⊆ interior (T.map '' K) := by
    rw [hts, ← T.map.image_interior]; exact image_mono hs
  have hnon : f ∘ T.map.symm ≠ 0 := by
    intro hz
    apply hne
    funext x
    simpa using congrFun hz (T.map x)
  have hreg : ContDiffOn ℝ 1 (f ∘ T.map.symm) (T.map '' T.regular) :=
    (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn T.inverseSmoothOn
  rw [← T.pullback_quotient f hf]
  apply TrialMollification.eigenvalue_le_piecewise_quotient (hC.comp hD) hcs hspace hnon _ hp
  filter_upwards [T.image_regular_ae] with y hy
  exact local_compact_extension (T.map.isOpenMap _ T.isOpen_regular) hreg hy

theorem measurable_jac (T : Deformation) : Measurable T.jac :=
  (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ (T.map : Plane → Plane))).abs

end Deformation

noncomputable def energyRate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p j dj : ℝ) (a da : V) : ℝ :=
  dj * ‖a‖^p + j*((fderiv ℝ (fun z : V => ‖z‖^p) a) da)

theorem energyRate_eq_stress {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℝ} (hp : 1 < p) (j dj : ℝ) (a da : V) :
    energyRate p j dj a da = dj*‖a‖^p+j*(p*‖a‖^(p-2)*⟪a,da⟫) := by
  simp [energyRate, fderiv_norm_rpow a hp]

private theorem energyRate_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p C W j dj : ℝ} {a da : V} (hp : 1 < p)
    (hC : 0 ≤ C) (hW : 0 ≤ W) (hj : |j| ≤ C) (hdj : |dj| ≤ C)
    (ha : ‖a‖ ≤ C*W) (hda : ‖da‖ ≤ C*W) :
    ‖energyRate p j dj a da‖ ≤ (C*(1+p)*C^p)*W^p := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p-1 := by linarith
  have hCW := mul_nonneg hC hW
  have hD := (fderiv ℝ (fun z : V => ‖z‖^p) a).le_opNorm da
  rw [norm_fderiv_norm_id_rpow a hp] at hD
  have hD' : ‖(fderiv ℝ (fun z : V => ‖z‖^p) a) da‖ ≤ p*(C*W)^(p-1)*(C*W) :=
    hD.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ha hp1) hp0)
      hda (norm_nonneg _) (mul_nonneg hp0 (Real.rpow_nonneg hCW _)))
  have hpow : (C*W)^(p-1)*(C*W) = (C*W)^p := by
    rw [← Real.rpow_add_one' hCW (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  calc
    _ ≤ ‖dj*‖a‖^p‖ + ‖j*((fderiv ℝ (fun z : V => ‖z‖^p) a) da)‖ := norm_add_le _ _
    _ ≤ C*(C*W)^p + C*(p*(C*W)^(p-1)*(C*W)) := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg a) p)]
      exact add_le_add (mul_le_mul hdj (Real.rpow_le_rpow (norm_nonneg _) ha hp0)
        (Real.rpow_nonneg (norm_nonneg _) _) hC)
        (mul_le_mul hj hD' (abs_nonneg _) hC)
    _ = _ := by rw [mul_assoc p _ _,hpow,Real.mul_rpow hC hW]; ring

theorem material_energy_derivative {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (j dj : ℝ → Plane → ℝ) (a da : ℝ → Plane → V) (W : Plane → ℝ)
    (hW : ∀ᵐ x, 0 ≤ W x) (hInt : Integrable (fun x => W x^p))
    (hjm : ∀ t, Measurable (j t)) (ham : ∀ t, Measurable (a t))
    (hdjm : Measurable (dj 0)) (hdam : Measurable (da 0))
    (hreg : ∀ᵐ x, ∀ t ∈ ball (0:ℝ) 1,
      HasDerivAt (fun s => j s x) (dj t x) t ∧ HasDerivAt (fun s => a s x) (da t x) t ∧
      |j t x| ≤ C ∧ |dj t x| ≤ C ∧ ‖a t x‖ ≤ C*W x ∧ ‖da t x‖ ≤ C*W x) :
    HasDerivAt (fun t => ∫ x, j t x*‖a t x‖^p)
      (∫ x, dj 0 x*‖a 0 x‖^p + j 0 x*(p*‖a 0 x‖^(p-2)*⟪a 0 x,da 0 x⟫)) 0 := by
  have hmeas (t : ℝ) : Measurable (fun x => j t x*‖a t x‖^p) :=
    (hjm t).mul ((ham t).norm.pow_const p)
  have hi : Integrable (fun x => j 0 x*‖a 0 x‖^p) := (hInt.const_mul (C*C^p)).mono'
    (hmeas _).aestronglyMeasurable (by
      filter_upwards [hreg,hW] with x hx hpos
      obtain ⟨_,_,hj,_,ha,_⟩ := hx 0 (mem_ball_self (by norm_num))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hh := mul_le_mul hj (Real.rpow_le_rpow (norm_nonneg _) ha (by linarith : 0 ≤ p))
        (Real.rpow_nonneg (norm_nonneg _) _) hC
      rw [Real.mul_rpow hC hpos, ←mul_assoc] at hh
      exact hh)
  have hRate : AEStronglyMeasurable (fun x => energyRate p (j 0 x) (dj 0 x) (a 0 x) (da 0 x)) volume := by
    simp only [energyRate_eq_stress hp]
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun t => (hmeas t).aestronglyMeasurable) hi hRate
    (bound := fun x => (C*(1+p)*C^p)*W x^p)
    (F' := fun t x => energyRate p (j t x) (dj t x) (a t x) (da t x)) ?_
    (hInt.const_mul _) ?_
  · simpa only [energyRate_eq_stress hp] using h.2
  · filter_upwards [hreg,hW] with x hx hpos
    intro t ht
    obtain ⟨_,_,hj,hdj,ha,hda⟩ := hx t ht
    exact energyRate_bound hp hC hpos hj hdj ha hda
  · filter_upwards [hreg] with x hx
    intro t ht
    obtain ⟨hj,ha,_⟩ := hx t ht
    have hh := ((hasFDerivAt_norm_rpow (a t x) hp).comp_hasDerivAt t ha)
    simpa only [energyRate, fderiv_norm_rpow _ hp, Function.comp_def, mul_comm (j t x)] using hj.fun_mul hh

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped ENNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.ShapeVariation

theorem integral_power_of_lp_approx {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (v : ℕ → Plane → E) (u : Plane → E)
    (w : ℕ → Plane → F) (g : Plane → F) (hv : ∀ n, MemLp (v n) (ENNReal.ofReal p) volume)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hwm : ∀ n, AEStronglyMeasurable (w n) volume)
    (hgm : AEStronglyMeasurable g volume)
    (hb : ∀ n, ∀ᵐ x, ‖w n x‖ ≤ C*‖v n x‖)
    (hg : ∀ᵐ x, ‖g x‖ ≤ C*‖u x‖)
    (hbg : ∀ n, ∀ᵐ x, ‖w n x-g x‖ ≤ C*‖v n x-u x‖)
    (hlim : Tendsto (fun n => lpNorm (v n-u) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖w n x‖^p) atTop (𝓝 (∫ x, ‖g x‖^p)) := by
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ q := by simpa [q] using (ENNReal.ofReal_le_ofReal hp)
  have hw (n) : MemLp (w n) q volume := (hv n).of_le_mul (hwm n) (hb n)
  have hgm' : MemLp g q volume := hu.of_le_mul hgm hg
  have hdiff (n : ℕ) : lpNorm (w n-g) q volume ≤ C*lpNorm (v n-u) q volume := by
    have hi := (hv n).sub hu
    have ho := (hw n).sub hgm'
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi.eLpNorm_ne_top)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := w n-g) (g := v n-u) (hbg n) q)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      toReal_eLpNorm hi.aestronglyMeasurable, toReal_eLpNorm ho.aestronglyMeasurable] using h
  have hdlim : Tendsto (fun n => lpNorm (w n-g) q volume) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => lpNorm_nonneg) hdiff
    simpa using hlim.const_mul C
  have hnorms : Tendsto (fun n => lpNorm (w n) q volume) atTop (𝓝 (lpNorm g q volume)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ hdlim
    intro n
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub (f := g) (hw n) hq]
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := w n) hgm' hq]
  have hint (a : Plane → F) (ha : AEStronglyMeasurable a volume) :
      (lpNorm a q volume)^p = ∫ x, ‖a x‖^p := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [q,hp0]) (by simp [q]) ha]
    simp only [q, ENNReal.toReal_ofReal hp0.le, ← Real.rpow_mul (integral_nonneg fun x =>
      Real.rpow_nonneg (norm_nonneg (a x)) p), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  simpa only [hint _ (hwm _),hint _ hgm] using hnorms.rpow_const (p := p) (Or.inr hp0.le)

theorem weighted_power_approx {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p M L : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (J : Plane → ℝ) (hJm : Measurable J) (hJ0 : ∀ x, 0 ≤ J x) (hJ : ∀ᵐ x, J x ≤ M)
    (A : Plane → E → F) (hA : ∀ᵐ x, ∀ z, ‖A x z‖ ≤ L*‖z‖)
    (hAsub : ∀ x v w, A x v - A x w = A x (v-w))
    (f : ℕ → Plane → E) (g : Plane → E)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume)
    (hfA : ∀ n, AEStronglyMeasurable (fun x => A x (f n x)) volume)
    (hgA : AEStronglyMeasurable (fun x => A x (g x)) volume)
    (hlim : Tendsto (fun n => lpNorm (f n-g) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, J x*‖A x (f n x)‖^p) atTop (𝓝 (∫ x, J x*‖A x (g x)‖^p)) := by
  have hp0 : 0 < p := by linarith
  let w (x : Plane) := (J x)^p⁻¹
  have hwm : Measurable w := hJm.pow_const _
  have hw0 (x) : 0 ≤ w x := Real.rpow_nonneg (hJ0 x) _
  have hwb : ∀ᵐ x, w x ≤ M^p⁻¹ :=
    hJ.mono fun x hx => Real.rpow_le_rpow (hJ0 x) hx (inv_nonneg.mpr hp0.le)
  have hpow (x) (v : E) : ‖w x*‖A x v‖‖^p = J x*‖A x v‖^p := by
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 _) (norm_nonneg _)),
      Real.mul_rpow (hw0 _) (norm_nonneg _)]
    simp only [w, ← Real.rpow_mul (hJ0 x), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hbound (x) (hw : w x ≤ M^p⁻¹) (h : ∀ z, ‖A x z‖ ≤ L*‖z‖) (z) :
      w x*‖A x z‖ ≤ (M^p⁻¹*L)*‖z‖ := by
    rw [mul_assoc]
    exact mul_le_mul hw (h z) (norm_nonneg _) (Real.rpow_nonneg hM _)
  have h := integral_power_of_lp_approx hp (mul_nonneg (Real.rpow_nonneg hM p⁻¹) hL)
    f g (fun n x => w x*‖A x (f n x)‖) (fun x => w x*‖A x (g x)‖) hf hg
    (fun n => hwm.aestronglyMeasurable.mul (hfA n).norm) (hwm.aestronglyMeasurable.mul hgA.norm)
    ?_ ?_ ?_ hlim
  · simpa only [hpow] using h
  · intro n
    filter_upwards [hwb,hA] with x hx hA'
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 _) (norm_nonneg _))]
    exact hbound x hx hA' _
  · filter_upwards [hwb,hA] with x hx hA'
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 _) (norm_nonneg _))]
    exact hbound x hx hA' _
  · intro n
    filter_upwards [hwb,hA] with x hx hA'
    rw [←mul_sub,norm_mul,Real.norm_of_nonneg (hw0 _),Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (hw0 x)).trans
    rw [hAsub]
    exact hbound x hx hA' _

def ZeroTraceTrial (K : Set Plane) (p : ℝ) (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) volume ∧ MemLp G (ENNReal.ofReal p) volume ∧
    ∃ f : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K) ∧
      Tendsto (fun n => lpNorm (f n-u) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
      Tendsto (fun n => lpNorm (fderiv ℝ (f n)-G) (ENNReal.ofReal p) volume) atTop (𝓝 0)

theorem Deformation.eigenvalue_le_sobolev_transport (T : Deformation) {K : Set Plane}
    (hK : IsCompact K) {p M L : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hjac : ∀ᵐ x : Plane, T.jac x ≤ M)
    (hinv : ∀ᵐ x : Plane, ‖fderiv ℝ T.map.symm (T.map x)‖ ≤ L)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hmass : 0 < ∫ x, T.jac x*|u x|^p) :
    firstEigenvalue (T.map '' K) p ≤
      (∫ x, T.jac x*‖(G x).comp (fderiv ℝ T.map.symm (T.map x))‖^p)/(∫ x, T.jac x*|u x|^p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hu,hG,f,hf,hfl,hGl⟩ := hz
  have hc (n) : HasCompactSupport (f n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.trans interior_subset)
  have hfm (n) : MemLp (f n) (ENNReal.ofReal p) volume :=
    (hf n).1.continuous.memLp_of_hasCompactSupport (hc n)
  have hGm (n) : MemLp (fderiv ℝ (f n)) (ENNReal.ofReal p) volume :=
    ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc n).fderiv ℝ)
  have hd := weighted_power_approx hp hM zero_le_one T.jac T.measurable_jac (fun _ => abs_nonneg _) hjac
    (fun _ (t : ℝ) => t) (Eventually.of_forall fun _ _ => by simp) (fun _ _ _ => rfl)
    f u hfm hu (fun n => (hfm n).aestronglyMeasurable) hu.aestronglyMeasurable hfl
  simp only [Real.norm_eq_abs] at hd
  let B (x : Plane) := fderiv ℝ T.map.symm (T.map x)
  have hBm : Measurable B := (measurable_fderiv ℝ (T.map.symm : Plane → Plane)).comp T.map.continuous.measurable
  have hmeas (F : Plane → Plane →L[ℝ] ℝ) (h : AEStronglyMeasurable F volume) :
      AEStronglyMeasurable (fun x => (F x).comp (B x)) volume :=
    (continuous_fst.clm_comp continuous_snd).comp_aestronglyMeasurable
      (h.prodMk hBm.aestronglyMeasurable)
  have hn := weighted_power_approx hp hM hL T.jac T.measurable_jac (fun _ => abs_nonneg _) hjac
    (fun x (v : Plane →L[ℝ] ℝ) => v.comp (B x)) (hinv.mono fun x hx v =>
      (v.opNorm_comp_le _).trans (by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
    (fun _ _ _ => rfl) (fun n => fderiv ℝ (f n)) G hGm hG
    (fun n => hmeas _ (hGm n).aestronglyMeasurable) (hmeas _ hG.aestronglyMeasurable) hGl
  apply ge_of_tendsto (hn.div hd hmass.ne')
  filter_upwards [hd.eventually_const_lt hmass] with n hpos
  have hne : f n ≠ 0 := by
    intro he
    simp [he,Real.zero_rpow hp0.ne'] at hpos
  exact T.eigenvalue_le_transportedQuotient hK (hf n).1 hne (hf n).2 hp0

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Metric Filter MeasureTheory

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.MinimizingTrials

open BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.GroundStateLimit

set_option maxHeartbeats 950000 in
private theorem dual_strict : StrictConvexSpace ℝ (Plane →L[ℝ] ℝ) := by
  let e := (InnerProductSpace.toDual ℝ Plane).symm
  apply StrictConvexSpace.of_norm_add_ne_two
  intro a b ha hb hab he
  have eqn : ‖e a‖ = ‖e b‖ := by simpa only [e.norm_map] using ha.trans hb.symm
  have h := (norm_midpoint_lt_iff eqn).mpr (fun h => hab (e.injective h))
  rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),←map_add,e.norm_map,e.norm_map,ha,he] at h
  norm_num at h

set_option maxHeartbeats 950000 in
private theorem lp_power_GroundStateLimit {E : Type} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p)
    {f : Plane → E} (hf : MemLp f (ENNReal.ofReal p) volume) :
    ‖hf.toLp f‖^p = energy p volume f := by
  rw [Lp.norm_toLp,toReal_eLpNorm hf.1,lpNorm_power hp hf.1]

set_option maxHeartbeats 950000 in
theorem lp_limit {E : Type} [NormedAddCommGroup E] {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {f : ℕ → Plane → E}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume) {U : Lp E (ENNReal.ofReal p) volume}
    (ht : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 U)) :
    Tendsto (fun n => lpNorm (f n-(U : Plane → E)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have h := (ht.sub tendsto_const_nhds (b := U)).norm
  simp only [sub_self,norm_zero] at h
  apply h.congr
  intro n
  change ‖(hf n).toLp (f n)-U‖ = _
  calc
    _ = ‖(hf n).toLp (f n)-(Lp.memLp U).toLp (U : Plane → E)‖ := by rw [Lp.toLp_coeFn]
    _ = _ := by rw [←MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm ((hf n).sub (Lp.memLp U)).1]

set_option maxHeartbeats 950000 in
private theorem mid_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ} (f g : Plane → V) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) :
    MemLp ((1/2:ℝ) • (f+g)) (ENNReal.ofReal p) volume :=
  (hf.add hg).const_smul (1/2:ℝ)

set_option maxHeartbeats 950000 in
theorem attained_with_gradient_limit {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (f : ℕ → Plane → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧ energy p volume (f n) = 1)
    (he : Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)))
    (hm : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume)
    (U : Lp ℝ (ENNReal.ofReal p) volume) (hU : Tendsto (fun n => (hm n).toLp (f n)) atTop (𝓝 U)) :
    ∃ G : Lp (Plane →L[ℝ] ℝ) (ENNReal.ofReal p) volume,
      ZeroTraceTrial K p U G ∧ energy p volume (U : Plane → ℝ) = 1 ∧
      energy p volume (G : Plane → Plane →L[ℝ] ℝ) = firstEigenvalue K p ∧
      Tendsto (fun n => lpNorm (fderiv ℝ (f n)-(G : Plane → Plane →L[ℝ] ℝ)) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by
  let _ := dual_strict
  have hp0 : 0 < p := by linarith
  let D (n : ℕ) : Plane → Plane →L[ℝ] ℝ := fderiv ℝ (f n)
  let m (i j : ℕ) : Plane → ℝ := (1/2:ℝ) • (f i + f j)
  let H (i j : ℕ) : Plane → Plane →L[ℝ] ℝ := (1/2:ℝ) • (D i + D j)
  have hcpt (n : ℕ) : HasCompactSupport (f n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.1.trans interior_subset)
  have hDm (n : ℕ) : MemLp (D n) (ENNReal.ofReal p) volume :=
    ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      ((hcpt n).fderiv ℝ)
  have hmm (i j : ℕ) : MemLp (m i j) (ENNReal.ofReal p) volume := mid_mem (f i) (f j) (hm i) (hm j)
  have hHm (i j : ℕ) : MemLp (H i j) (ENNReal.ofReal p) volume := mid_mem (V := Plane →L[ℝ] ℝ) (D i) (D j) (hDm i) (hDm j)
  have fstlim : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [←prod_atTop_atTop_eq]; exact tendsto_fst
  have sndlim : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [←prod_atTop_atTop_eq]; exact tendsto_snd
  have hmass : ‖U‖^p = 1 := by
    have h := (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hU.norm
    apply tendsto_nhds_unique h
    apply (tendsto_const_nhds (x := (1:ℝ))).congr
    intro n
    exact ((lp_power_GroundStateLimit hp0 (hm n)).trans (hf n).2.2).symm
  have hmid : Tendsto (fun ij : ℕ × ℕ => energy p volume (m ij.1 ij.2)) atTop (𝓝 1) := by
    have hmidU : (1/2:ℝ) • (U+U) = U := by module
    have h := ((hU.comp fstlim).add (hU.comp sndlim)).const_smul (1/2:ℝ)
    rw [hmidU] at h
    have h' := (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp h.norm
    convert h' using 1
    · funext ij
      change energy p volume (m ij.1 ij.2) = ‖(1/2:ℝ) • ((hm ij.1).toLp (f ij.1)+(hm ij.2).toLp (f ij.2))‖^p
      rw [←MemLp.toLp_add,←MemLp.toLp_const_smul,lp_power_GroundStateLimit hp0]
    · rw [hmass]
  have hlower (i j : ℕ) : firstEigenvalue K p * energy p volume (m i j) ≤ energy p volume (H i j) := by
    have hd : fderiv ℝ (m i j) = H i j := by
      funext x
      exact ((((hf i).1.differentiable (by simp) x).hasFDerivAt.add
        ((hf j).1.differentiable (by simp) x).hasFDerivAt).const_smul (1/2:ℝ)).fderiv
    rw [←hd]
    have hsmooth : ContDiff ℝ ∞ (m i j) := ((hf i).1.add (hf j).1).const_smul (1/2:ℝ)
    apply eigenvalue_mul_mass (f := m i j) hK hsmooth _ hp0
    exact (tsupport_smul_subset_right (fun _ : Plane => (1/2:ℝ)) (f i+f j)).trans
      ((tsupport_add ..).trans (union_subset (hf i).2.1 (hf j).2.1))
  have hnonneg (i j : ℕ) : energy p volume (H i j) ≤ (energy p volume (D i)+energy p volume (D j))/2 := by
    have hi := energy_integrable hp0 (hDm i)
    have hj := energy_integrable hp0 (hDm j)
    have h := integral_mono (energy_integrable hp0 (hHm i j)) ((hi.add hj).div_const 2)
      (fun x => sub_nonneg.mp (deficit_nonneg hp (D i x) (D j x)))
    simpa only [energy,integral_div,Pi.add_apply,integral_add hi hj] using h
  have hlim := ((he.comp fstlim).add (he.comp sndlim)).div_const 2
  have hub := hlim.sub (hmid.const_mul (firstEigenvalue K p))
  have hgap : Tendsto (fun ij : ℕ × ℕ => (energy p volume (D ij.1)+energy p volume (D ij.2))/2 -
      energy p volume (H ij.1 ij.2)) atTop (𝓝 0) := by
    apply squeeze_zero (fun ij : ℕ × ℕ => sub_nonneg.mpr (hnonneg ij.1 ij.2))
      (g := fun ij : ℕ × ℕ => (energy p volume (D ij.1)+energy p volume (D ij.2))/2 -
        firstEigenvalue K p*energy p volume (m ij.1 ij.2))
      (fun ij => sub_le_sub_left (hlower ij.1 ij.2) _)
    exact (show (firstEigenvalue K p+firstEigenvalue K p)/2-firstEigenvalue K p*1=0 by ring) ▸ hub
  obtain ⟨B,hB⟩ := he.bddAbove_range
  have hc := gradients_cauchy hp D hDm (fun n => hB (mem_range_self n)) hgap
  obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨G,⟨(Lp.memLp U),(Lp.memLp G),f,fun n => ⟨(hf n).1,(hf n).2.1⟩,lp_limit hm hU,lp_limit hDm hG⟩,?_,?_,lp_limit hDm hG⟩
  · rw [←lp_power_GroundStateLimit hp0 (Lp.memLp U),Lp.toLp_coeFn]; exact hmass
  · rw [←lp_power_GroundStateLimit hp0 (Lp.memLp G),Lp.toLp_coeFn]
    apply tendsto_nhds_unique ((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hG.norm)
    apply he.congr
    intro n
    exact (lp_power_GroundStateLimit hp0 (hDm n)).symm

set_option maxHeartbeats 950000 in
theorem attained_of_value_limit {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (f : ℕ → Plane → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧ energy p volume (f n) = 1)
    (he : Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)))
    (hm : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume)
    (U : Lp ℝ (ENNReal.ofReal p) volume) (hU : Tendsto (fun n => (hm n).toLp (f n)) atTop (𝓝 U)) :
    ∃ G : Lp (Plane →L[ℝ] ℝ) (ENNReal.ofReal p) volume,
      ZeroTraceTrial K p U G ∧ energy p volume (U : Plane → ℝ) = 1 ∧
      energy p volume (G : Plane → Plane →L[ℝ] ℝ) = firstEigenvalue K p := by
  obtain ⟨G,hz,hmass,henergy,_⟩ := attained_with_gradient_limit hK hp f hf he hm U hU
  exact ⟨G,hz,hmass,henergy⟩

end BlaschkeLebesgue.GroundStateLimit

end

section

open MeasureTheory Set Filter Topology

open scoped ContDiff

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.SymmetricTrials

variable {ι : Type*} [Fintype ι]

noncomputable def powerMean (p ε : ℝ) (y : ι → ℝ) : ℝ :=
  (∑ i, (y i ^ 2 + ε ^ 2) ^ (p / 2)) ^ (1 / p) -
    (∑ _i : ι, (0 ^ 2 + ε ^ 2) ^ (p / 2)) ^ (1 / p)

@[simp] lemma powerMean_zero (p ε : ℝ) : powerMean p ε (0 : ι → ℝ) = 0 := by
  simp [powerMean]

lemma powerMean_nonneg {p : ℝ} (hp : 0 ≤ p) (ε : ℝ) (y : ι → ℝ) : 0 ≤ powerMean p ε y := by
  unfold powerMean
  apply sub_nonneg.2
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
    (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  nlinarith [sq_nonneg (y i)]

lemma powerMean_perm (p ε : ℝ) (y : ι → ℝ) (σ : Equiv.Perm ι) :
    powerMean p ε (y ∘ σ) = powerMean p ε y := by
  unfold powerMean
  rw [show (∑ i, ((y ∘ σ) i ^ 2 + ε ^ 2) ^ (p / 2)) =
    ∑ i, (y i ^ 2 + ε ^ 2) ^ (p / 2) from Equiv.sum_comp σ (fun i => (y i ^ 2 + ε ^ 2) ^ (p / 2))]

lemma continuous_powerMean {X : Type*} [TopologicalSpace X] {p : ℝ} (hp : 0 < p)
    {ε : X → ℝ} (hε : Continuous ε) {y : ι → X → ℝ} (hy : ∀ i, Continuous (y i)) :
    Continuous (fun x => powerMean p (ε x) (fun i => y i x)) := by
  unfold powerMean
  apply Continuous.sub
  · exact (continuous_finsetSum _ fun i _ => ((hy i).pow 2 |>.add (hε.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))).rpow_const (fun _ => Or.inr (by positivity))
  · exact (continuous_finsetSum _ fun _ _ => (continuous_const.add (hε.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))).rpow_const (fun _ => Or.inr (by positivity))

lemma contDiff_powerMean [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) {ε : ℝ} (hε : 0 < ε) {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => powerMean p ε (fun i => f i x)) := by
  unfold powerMean
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.rpow_const_of_ne
  · exact ContDiff.sum (fun i _ => (((hf i).pow 2).add contDiff_const).rpow_const_of_ne
      (fun x => by positivity))
  · intro x
    exact (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos
      (by positivity : 0 < f i x ^ 2 + ε ^ 2) _) Finset.univ_nonempty).ne'

private lemma powerMean_as_norm {p : ℝ} (hp : 0 < p) (ε : ℝ) (y : ι → ℝ) :
    powerMean p ε y =
      ‖WithLp.toLp (ENNReal.ofReal p) (fun i => (⟨y i,ε⟩ : ℂ))‖ -
      ‖WithLp.toLp (ENNReal.ofReal p) (fun _ : ι => (⟨0,ε⟩ : ℂ))‖ := by
  have hpr := ENNReal.toReal_ofReal hp.le
  have hpow (s : ℝ) : ‖(⟨s, ε⟩ : ℂ)‖ ^ p = (s ^ 2 + ε ^ 2) ^ (p/2) := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_rpow, ← Real.rpow_mul (show 0 ≤ s*s+ε*ε by nlinarith [sq_nonneg s, sq_nonneg ε])]
    congr 1 <;> ring
  simp only [powerMean, PiLp.norm_eq_sum (by rwa [hpr] : 0 < (ENNReal.ofReal p).toReal),
    hpr, hpow]

private lemma powerMean_lipschitz {p : ℝ} (hp : 1 < p) (ε : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    LipschitzWith 1 (fun y : PiLp (ENNReal.ofReal p) (fun _ : ι => ℝ) => powerMean p ε y.ofLp) := by
  have hp0 : 0 < p := by linarith
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, powerMean_as_norm hp0, powerMean_as_norm hp0,
    sub_sub_sub_cancel_right]
  apply (abs_norm_sub_norm_le _ _).trans_eq
  rw [← dist_eq_norm, PiLp.dist_eq_sum (by rwa [ENNReal.toReal_ofReal hp0.le]), PiLp.dist_eq_sum (by rwa [ENNReal.toReal_ofReal hp0.le])]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hxy : (⟨x.ofLp i, ε⟩ : ℂ) - ⟨y.ofLp i, ε⟩ = ↑(x.ofLp i - y.ofLp i) := by
    apply Complex.ext <;> simp
  simp only [dist_eq_norm, hxy, Complex.norm_real]

theorem fderiv_powerMean_energy [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {p ε : ℝ}
    (hp : 1 < p) (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (fun y => powerMean p ε (fun i => f i y)) x‖ ^ p ≤
      ∑ i, ‖fderiv ℝ (f i) x‖ ^ p := by
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have : Fact (1 ≤ q) := ⟨(ENNReal.one_le_ofReal.mpr hp.le)⟩
  let Φ (y : PiLp q (fun _ : ι => ℝ)) := powerMean p ε y.ofLp
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_powerMean p hε (fun i => (PiLp.proj q (𝕜 := ℝ) (fun _ : ι => ℝ) i).contDiff)
  let F (y : E) := WithLp.toLp q (fun i => f i y)
  let D := (PiLp.continuousLinearEquiv q ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) x))
  have hF : HasFDerivAt F D x := (PiLp.hasFDerivAt_toLp q _).comp x
    (hasFDerivAt_pi.mpr fun i => ((hf i).differentiable (by simp) x).hasFDerivAt)
  have hD : ‖D‖ ≤ (∑ i, ‖fderiv ℝ (f i) x‖ ^ p) ^ (1/p) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [PiLp.norm_eq_sum (by rwa [hq] : 0 < q.toReal), hq]
    have hv : ‖v‖ = (‖v‖ ^ p) ^ (1/p) := by
      rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
    rw [hv]
    rw [← Real.mul_rpow (by positivity) (by positivity), Finset.sum_mul]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    change ‖fderiv ℝ (f i) x v‖ ^ p ≤ _
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((fderiv ℝ (f i) x).le_opNorm v) hp0.le
  change ‖fderiv ℝ (Φ ∘ F) x‖ ^ p ≤ _
  rw [fderiv_comp x (hΦ.differentiable (by simp) _) hF.differentiableAt, hF.fderiv]
  have h1 : ‖fderiv ℝ Φ (F x)‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (x₀ := F x) (powerMean_lipschitz hp ε)
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hp0).mp
  rw [← one_div]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using hD)))

private lemma powerMean_vanishes_outside {X : Type*} [TopologicalSpace X] (f : ι → X → ℝ)
    (p ε : ℝ) {x : X} (hx : x ∉ ⋃ i, tsupport (f i)) :
    powerMean p ε (fun i => f i x) = 0 := by
  have h : (fun i => f i x) = 0 := funext fun i =>
    image_eq_zero_of_notMem_tsupport (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩))
  rw [h, powerMean_zero]

theorem tsupport_powerMean_subset {X : Type*} [TopologicalSpace X] (f : ι → X → ℝ) (p ε : ℝ) :
    tsupport (fun x => powerMean p ε (fun i => f i x)) ⊆ ⋃ i, tsupport (f i) := by
  apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (powerMean_vanishes_outside f p ε h)

private lemma powerMean_zero_parameter {p : ℝ} (hp : 0 < p) (y : ι → ℝ) :
    |powerMean p 0 y| ^ p = ∑ i, |y i| ^ p := by
  have h1 (a : ℝ) : (a^2)^(p/2) = |a|^p := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  simp only [powerMean, zero_pow (by decide : 2 ≠ 0), add_zero, h1,
    Real.zero_rpow (by positivity : p/2 ≠ 0), Finset.sum_const_zero, Real.zero_rpow (by positivity : p⁻¹ ≠ 0),
    sub_zero, abs_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _),
    one_div, Real.rpow_inv_rpow (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) hp.ne']

theorem tendsto_powerMean_mass {f : ι → Plane → ℝ} (hf : ∀ i, Continuous (f i))
    (hc : ∀ i, HasCompactSupport (f i)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ => ∫ x, |powerMean p ε (fun i => f i x)| ^ p) (𝓝 0)
      (𝓝 (∑ i, ∫ x, |f i x| ^ p)) := by
  let k := ⋃ i, tsupport (f i)
  have hcompact : IsCompact k := isCompact_iUnion hc
  have H : ContinuousOn (fun ε : ℝ => ∫ x, |powerMean p ε (fun i => f i x)| ^ p) univ := by
    apply continuousOn_integral_of_compact_support (k := k) hcompact
    · exact ((continuous_powerMean hp continuous_fst (fun i => (hf i).comp continuous_snd)).abs.rpow_const
        (fun _ => Or.inr hp.le)).continuousOn
    · intro ε x _ hx
      simp [powerMean_vanishes_outside f p ε hx, Real.zero_rpow hp.ne']
  have hI := continuousOn_univ.mp H |>.continuousAt (x := 0) |>.tendsto
  simpa only [powerMean_zero_parameter hp, integral_finsetSum _ (fun i _ =>
     ((hf i).abs.rpow_const (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport
       ((hc i).abs.rpow_const hp.ne'))] using hI

theorem powerMean_energy_le [Nonempty ι] {f : ι → Plane → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hc : ∀ i, HasCompactSupport (f i)) {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    (∫ x, ‖fderiv ℝ (fun y => powerMean p ε (fun i => f i y)) x‖ ^ p) ≤
      ∑ i, ∫ x, ‖fderiv ℝ (f i) x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have intpow {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
      Integrable (fun x => ‖fderiv ℝ g x‖ ^ p) := by
    exact ((hg.continuous_fderiv (by simp)).norm.rpow_const fun _ => Or.inr hp0.le
      ).integrable_of_hasCompactSupport ((hs.fderiv ℝ).norm.rpow_const hp0.ne')
  have hs : HasCompactSupport (fun y => powerMean p ε (fun i => f i y)) :=
    (isCompact_iUnion hc).of_isClosed_subset (isClosed_tsupport _) (tsupport_powerMean_subset f p ε)
  rw [← integral_finsetSum _ (fun i _ => intpow (hf i) (hc i))]
  exact integral_mono (intpow (contDiff_powerMean p hε hf) hs)
    (integrable_finsetSum _ fun i _ => intpow (hf i) (hc i)) (fderiv_powerMean_energy hf hp hε)

private lemma test_mass_pos {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hne : f ≠ 0) {p : ℝ} (hp : 0 < p) : 0 < ∫ x, |f x| ^ p := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change f x ≠ 0 at hx
  exact (hf.continuous.abs.rpow_const (fun _ => Or.inr hp.le)
    ).integral_pos_of_hasCompactSupport_nonneg_nonzero (hc.abs.rpow_const hp.ne')
      (fun y => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (abs_pos.mpr hx) p).ne'

private lemma orbit_energy (L : Plane ≃ₗᵢ[ℝ] Plane) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (p : ℝ) : (∫ x, ‖fderiv ℝ (f ∘ L) x‖ ^ p) = ∫ x, ‖fderiv ℝ f x‖ ^ p := by
  have heq (x : Plane) : ‖fderiv ℝ (f ∘ L) x‖ = ‖fderiv ℝ f (L x)‖ := by
    rw [fderiv_comp x (hf.differentiable (by simp) _) L.hasFDerivAt.differentiableAt,
      L.hasFDerivAt.fderiv, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  simp_rw [heq]
  exact L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding (fun x => ‖fderiv ℝ f x‖ ^ p)

set_option maxHeartbeats 650000 in
theorem exists_nonnegative_invariant_trial {G : Type*} [Group G] [Fintype G]
    (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) {K : Set Plane} (hk : IsCompact K)
    (hi : (interior K).Nonempty) (hinv : ∀ g, (L g) ⁻¹' K = K)
    {p a : ℝ} (hp : 1 < p) (ha : firstEigenvalue K p < a) :
    ∃ u : Plane → ℝ, u ≠ 0 ∧ ContDiff ℝ ∞ u ∧ tsupport u ⊆ interior K ∧
      (∀ x, 0 ≤ u x) ∧ (∀ g x, u (L g x) = u x) ∧
      (∫ x, ‖fderiv ℝ u x‖ ^ p) / (∫ x, |u x| ^ p) < a := by
  classical
  have hp0 : 0 < p := by linarith
  let V : Set ℝ := {w | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
    w = (∫ x, ‖fderiv ℝ f x‖ ^ p) / ∫ x, |f x| ^ p}
  have hV : V.Nonempty := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨f, hsub, _, hf, _, hfx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_interior.mem_nhds hx)
    refine ⟨_,f,?_,hf,hsub,rfl⟩
    rintro rfl; simp at hfx
  obtain ⟨_, ⟨f, hne, hf, hs, rfl⟩, hfq⟩ := exists_lt_of_csInf_lt hV (show sInf V < a from ha)
  have hc : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)
  let m := ∫ x, |f x| ^ p
  let e := ∫ x, ‖fderiv ℝ f x‖ ^ p
  have hm : 0 < m := test_mass_pos hf hc hne hp0
  change e / m < a at hfq
  let fs (g : G) : Plane → ℝ := f ∘ (L g)
  have hcs (g : G) : HasCompactSupport (fs g) := hc.comp_homeomorph (L g).toHomeomorph
  have hfs (g : G) : ContDiff ℝ ∞ (fs g) := hf.comp (L g).contDiff
  let u (ε : ℝ) (x : Plane) := powerMean p ε (fun g => fs g x)
  have hsumMass : (∑ g : G, ∫ x, |fs g x| ^ p) = Fintype.card G * m := by
    have h (g : G) : (∫ x, |fs g x| ^ p) = m :=
      (L g).measurePreserving.integral_comp (L g).toHomeomorph.measurableEmbedding (fun x => |f x| ^ p)
    simp [h]
  have hsumEnergy : (∑ g : G, ∫ x, ‖fderiv ℝ (fs g) x‖ ^ p) = Fintype.card G * e := by
    have h (g : G) : (∫ x, ‖fderiv ℝ (fs g) x‖ ^ p) = e := orbit_energy (L g) hf p
    simp [h]
  let mass (ε : ℝ) := ∫ x, |u ε x| ^ p
  have hlim : Tendsto mass (𝓝 0) (𝓝 (Fintype.card G * m)) :=
    hsumMass ▸ tendsto_powerMean_mass (fun g => (hfs g).continuous) hcs hp0
  have hpos : 0 < (Fintype.card G : ℝ) * m := mul_pos (by exact_mod_cast Fintype.card_pos) hm
  have hrat : (Fintype.card G * e) / (Fintype.card G * m) < a := by
    rwa [mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℝ) ≠ 0)]
  have hevent := ((tendsto_const_nhds (x := (Fintype.card G : ℝ) * e)).div hlim hpos.ne').eventually_lt_const hrat
  obtain ⟨ε, hε, hmass, hratio⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < mass ε ∧
      Fintype.card G * e / mass ε < a := by
    apply Filter.Eventually.exists (f := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin, (hlim.eventually_const_lt hpos).filter_mono nhdsWithin_le_nhds,
      hevent.filter_mono nhdsWithin_le_nhds] with ε h1 h2 h3 using ⟨h1,h2,h3⟩
  have henergy : (∫ x, ‖fderiv ℝ (u ε) x‖ ^ p) ≤ Fintype.card G * e :=
    hsumEnergy ▸ powerMean_energy_le hfs hcs hp hε
  refine ⟨u ε, ?_, contDiff_powerMean p hε hfs, ?_, fun _ => powerMean_nonneg hp0.le _ _, ?_, ?_⟩
  · intro hz
    have hz' : mass ε = 0 := by simp [mass, hz, Real.zero_rpow hp0.ne']
    linarith
  · apply (tsupport_powerMean_subset fs p ε).trans
    apply iUnion_subset
    intro g
    calc
      tsupport (fs g) = (L g).toHomeomorph ⁻¹' tsupport f := tsupport_comp_eq_preimage f (L g).toHomeomorph
      _ ⊆ (L g).toHomeomorph ⁻¹' interior K := preimage_mono hs
      _ = interior K := ((L g).toHomeomorph.preimage_interior K).trans (congrArg interior (hinv g))
  · intro g x
    have h (j : G) : fs j ((L g) x) = fs (j * g) x := by
      change f ((L j) ((L g) x)) = f ((L (j*g)) x)
      rw [map_mul]; rfl
    exact (congrArg (powerMean p ε) (funext h)).trans (powerMean_perm p ε (fun j => fs j x) (Equiv.mulRight g))
  · exact (div_le_div_of_nonneg_right henergy hmass.le).trans_lt hratio

end BlaschkeLebesgue.SymmetricTrials

end

section

open Set Function MeasureTheory Metric Filter

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.RellichCompactness

lemma norm_integral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ} (hf : Integrable f μ)
    (hfp : Integrable (fun s => ‖f s‖ ^ p) μ) :
    ‖∫ s, f s ∂μ‖ ^ p ≤ ∫ s, ‖f s‖ ^ p ∂μ := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  apply (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm f) hp0).trans
  exact (convexOn_rpow hp).map_integral_le
    ((continuous_id.rpow_const fun _ => Or.inr hp0).continuousOn) isClosed_Ici
    (ae_of_all μ fun x => norm_nonneg (f x)) hf.norm hfp

private lemma segment_bound {p : ℝ} (hp : 1 ≤ p) {u : Plane → ℝ} (hu : ContDiff ℝ 1 u)
    (x h : Plane) :
    ‖u (x+h) - u x‖ ^ p ≤ ‖h‖ ^ p *
      ∫ s in Ioc (0:ℝ) 1, ‖fderiv ℝ u (x + s • h)‖ ^ p := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  let D := fun s : ℝ => fderiv ℝ u (x + s • h)
  let g := fun s : ℝ => D s h
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hD : Continuous D := (hu.continuous_fderiv (by simp)).comp (by fun_prop)
  have hg : Continuous g := hD.clm_apply continuous_const
  have hpow : Continuous (fun s => ‖g s‖ ^ p) := hg.norm.rpow_const fun _ => Or.inr hp0
  have hDpow : Continuous (fun s => ‖D s‖ ^ p) := hD.norm.rpow_const fun _ => Or.inr hp0
  have hi {a : ℝ → ℝ} (ha : Continuous a) : Integrable a μ :=
    ha.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hderiv (s : ℝ) : HasDerivAt (fun t : ℝ => u (x + t • h)) (g s) s := by
    have hline : HasDerivAt (fun t : ℝ => x + t • h) h s := by
      simpa using (((hasDerivAt_id s).smul_const h).const_add x)
    exact ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline)
  have hft : ∫ s, g s ∂μ = u (x+h)-u x := by
    simpa [μ, intervalIntegral.integral_of_le zero_le_one] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
        (fun s _ => hderiv s) (hg.intervalIntegrable _ _))
  rw [← hft]
  refine (norm_integral_rpow_le hp (hi hg) (hi hpow)).trans ?_
  change (∫ s, ‖g s‖ ^ p ∂μ) ≤ ‖h‖ ^ p * ∫ s, ‖D s‖ ^ p ∂μ
  rw [← integral_const_mul]
  apply integral_mono (hi hpow) ((hi hDpow).const_mul _)
  intro s
  have hh := Real.rpow_le_rpow (norm_nonneg _) ((D s).le_opNorm h) hp0
  simpa [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm] using hh

lemma integrable_translates {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : Plane → ℝ} (hf : Continuous f) (hi : Integrable f)
    {T : α → Plane} (hT : Continuous T) :
    Integrable (fun z : α × Plane => f (z.2 + T z.1)) (μ.prod volume) := by
  apply (integrable_prod_iff (hf.comp (continuous_snd.add (hT.comp continuous_fst))
    ).aestronglyMeasurable).2
  constructor
  · exact ae_of_all _ fun s => ((measurePreserving_add_right volume (T s)).integrable_comp_emb
      (MeasurableEquiv.addRight (T s)).measurableEmbedding).2 hi
  · change Integrable (fun s => ∫ x, ‖f (x + T s)‖) μ
    simpa only [integral_add_right_eq_self (fun x => ‖f x‖)] using
      (integrable_const (μ := μ) (∫ x, ‖f x‖))

set_option maxHeartbeats 300000 in
theorem translate_energy_le {p : ℝ} (hp : 1 ≤ p) {u : Plane → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (h : Plane) :
    (∫ x, ‖u (x+h) - u x‖ ^ p) ≤ ‖h‖ ^ p * ∫ x, ‖fderiv ℝ u x‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  let E := fun x => ‖fderiv ℝ u x‖ ^ p
  have hE : Continuous E := (hu.continuous_fderiv (by simp)).norm.rpow_const fun _ => Or.inr hp0.le
  have hEI : Integrable E :=
    hE.integrable_of_hasCompactSupport ((hc.fderiv ℝ).norm.rpow_const hp0.ne')
  have hF : Integrable (fun z : ℝ × Plane => E (z.2 + z.1 • h)) (μ.prod volume) := integrable_translates (α := ℝ) (μ := μ) (f := E) (T := fun s : ℝ => s • h) hE hEI (continuous_id.smul continuous_const : Continuous (fun s : ℝ => s • h))
  have hdiff : Continuous (fun x => u (x+h)-u x) :=
    (hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous
  have hcompact : HasCompactSupport (fun x => u (x+h)-u x) :=
    (hc.comp_homeomorph (Homeomorph.addRight h)).sub hc
  have hDi : Integrable (fun x => ‖u (x+h)-u x‖ ^ p) := (hdiff.norm.rpow_const fun _ => Or.inr hp0.le
    ).integrable_of_hasCompactSupport (hcompact.norm.rpow_const hp0.ne')
  have hswap := integral_integral_swap (μ := μ) (ν := volume)
    (f := fun (s : ℝ) (x : Plane) => E (x + s • h)) hF
  calc
    _ ≤ ∫ x, ‖h‖ ^ p * ∫ s, E (x + s • h) ∂μ :=
      integral_mono hDi ((Integrable.integral_prod_right (f := fun z : ℝ × Plane => E (z.2 + z.1 • h)) hF).const_mul _) fun x => segment_bound hp hu x h
    _ = _ := by
      rw [integral_const_mul, ← hswap]
      simp only [integral_add_right_eq_self E, integral_const, probReal_univ, one_smul]
      rfl

noncomputable def kernelMeasure (φ : ContDiffBump (0 : Plane)) : Measure Plane :=
  volume.withDensity fun s => ENNReal.ofReal (φ.normed volume s)

instance (φ : ContDiffBump (0 : Plane)) : IsProbabilityMeasure (kernelMeasure φ) where
  measure_univ := by
    rw [kernelMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
        (ae_of_all _ φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

lemma kernelMeasure_ae_norm (φ : ContDiffBump (0 : Plane)) :
    ∀ᵐ s ∂kernelMeasure φ, ‖s‖ ≤ φ.rOut := by
  apply (ae_withDensity_iff φ.continuous_normed.measurable.ennreal_ofReal).2
  filter_upwards with s hs
  have hmem : s ∈ support (φ.normed volume) := fun h => hs (by simp [h])
  rw [φ.support_normed_eq] at hmem
  exact (show ‖s‖ < φ.rOut by simpa [mem_ball] using hmem).le

lemma smooth_eq_kernel_integral (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) (x : Plane) :
    TrialMollification.smooth φ u x = ∫ s, u (x-s) ∂kernelMeasure φ := by
  rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul
    φ.continuous_normed.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (φ.nonneg_normed _), smul_eq_mul]
  rfl

private lemma translated_difference_integrable {μ : Measure Plane} [IsFiniteMeasure μ]
    {p : ℝ} (hp : 0 < p) {u : Plane → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun z : Plane × Plane => ‖u (z.2 - z.1) - u z.2‖ ^ p) (μ.prod volume) := by
  let q := ENNReal.ofReal p
  have hq0 : q ≠ 0 := by simp [q,hp]
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq : q.toReal = p := ENNReal.toReal_ofReal hp.le
  let P := fun y => ‖u y‖ ^ p
  have hP : Continuous P := hu.norm.rpow_const fun _ => Or.inr hp.le
  have hi : Integrable P := hP.integrable_of_hasCompactSupport (hc.norm.rpow_const hp.ne')
  have hA : MemLp (fun z : Plane × Plane => u (z.2 - z.1)) q (μ.prod volume) := by
    apply (integrable_norm_rpow_iff (hu.comp (continuous_snd.sub continuous_fst)
      ).aestronglyMeasurable hq0 hqt).1
    rw [hq]
    change Integrable (fun z : Plane × Plane => P (z.2-z.1)) (μ.prod volume)
    simpa only [sub_eq_add_neg] using
      (integrable_translates (μ := μ) (f := P) (T := fun s : Plane => -s) hP hi continuous_neg)
  have hB : MemLp (fun z : Plane × Plane => u z.2) q (μ.prod volume) := by
    apply (integrable_norm_rpow_iff (hu.comp continuous_snd).aestronglyMeasurable hq0 hqt).1
    rw [hq]
    change Integrable (fun z : Plane × Plane => P z.2) (μ.prod volume)
    simpa only [add_zero] using
      (integrable_translates (μ := μ) (f := P) (T := fun _ : Plane => 0) hP hi (continuous_const : Continuous (fun _ : Plane => (0 : Plane))))
  simpa only [hq,Pi.sub_apply] using (hA.sub hB).integrable_norm_rpow hq0 hqt

theorem smooth_energy_error {p : ℝ} (hp : 1 ≤ p) {u : Plane → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (φ : ContDiffBump (0 : Plane)) :
    (∫ x, ‖TrialMollification.smooth φ u x - u x‖ ^ p) ≤
      φ.rOut ^ p * ∫ x, ‖fderiv ℝ u x‖ ^ p := by
  let μ := kernelMeasure φ
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hu.continuous
  have hsub (x : Plane) : MemLp (fun s => u (x-s)-u x) (ENNReal.ofReal p) μ := by
    apply (memLp_top_of_bound _ (C+C) _).mono_exponent le_top
    · exact ((hu.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
        ).aestronglyMeasurable
    · exact ae_of_all _ fun s => (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))
  have hpow (x : Plane) : Integrable (fun s => ‖u (x-s)-u x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (hsub x).integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
  have hlocal (x : Plane) : ‖TrialMollification.smooth φ u x - u x‖ ^ p ≤
      ∫ s, ‖u (x-s)-u x‖ ^ p ∂μ := by
    have hi : Integrable (fun s => u (x-s)) μ := Integrable.of_bound
      (hu.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable C
      (ae_of_all _ fun s => hC _)
    have hI := (norm_integral_rpow_le hp (hi.sub (integrable_const (u x))) (hpow x))
    simpa only [integral_sub hi (integrable_const (u x)), integral_const, probReal_univ,
      one_smul, smooth_eq_kernel_integral, Pi.sub_apply] using hI
  have hF : Integrable (fun z : Plane × Plane => ‖u (z.2-z.1) - u z.2‖ ^ p) (μ.prod volume) :=
    translated_difference_integrable hp0 hu.continuous hc
  have hsm := (TrialMollification.contDiff_smooth φ hu.continuous).continuous
  have hsc : HasCompactSupport (TrialMollification.smooth φ u) :=
    φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc
  have hi : Integrable (fun x => ‖TrialMollification.smooth φ u x-u x‖ ^ p) :=
    ((hsm.sub hu.continuous).norm.rpow_const fun _ => Or.inr hp0.le).integrable_of_hasCompactSupport
      ((hsc.sub hc).norm.rpow_const hp0.ne')
  calc
    _ ≤ ∫ x, ∫ s, ‖u (x-s) - u x‖ ^ p ∂μ :=
      integral_mono hi hF.integral_prod_right hlocal
    _ = ∫ s, (∫ x, ‖u (x-s) - u x‖ ^ p) ∂μ :=
      (integral_integral_swap (f := fun s x => ‖u (x-s)-u x‖ ^ p) hF).symm
    _ ≤ ∫ _ : Plane, φ.rOut ^ p * (∫ x, ‖fderiv ℝ u x‖ ^ p) ∂μ := by
      apply integral_mono_ae hF.integral_prod_left (integrable_const _)
      filter_upwards [kernelMeasure_ae_norm φ] with s hs
      have hb := translate_energy_le hp hu hc (-s)
      rw [norm_neg] at hb
      simp only [sub_eq_add_neg]
      exact hb.trans <|
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg s) hs hp0.le)
          (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := by simp

end BlaschkeLebesgue.RellichCompactness

end

section

open Set Function MeasureTheory Metric Filter

open scoped ContDiff Topology ENNReal NNReal BoundedContinuousFunction

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.RellichCompactness

private lemma norm_integral_of_common_support {K : Set Plane} (hK : IsCompact K)
    {p M : ℝ} (hp : 1 ≤ p) {u : Plane → ℝ} (hu : Continuous u)
    (hc : tsupport u ⊆ K) (hM : (∫ x, ‖u x‖ ^ p) ≤ M) :
    (∫ x, ‖u x‖) ≤ volume.real K + M := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hcs : HasCompactSupport u := hK.of_isClosed_subset isClosed_closure hc
  have hi : Integrable u := hu.integrable_of_hasCompactSupport hcs
  have hpi : Integrable (fun x => ‖u x‖ ^ p) := (hu.norm.rpow_const fun _ => Or.inr hp0.le
    ).integrable_of_hasCompactSupport (hcs.norm.rpow_const hp0.ne')
  have hzero (x : Plane) (hx : x ∉ K) : u x = 0 :=
    notMem_support.mp (fun h => hx (hc (subset_closure h)))
  have hI : IntegrableOn (fun _ : Plane => (1:ℝ)) K := integrableOn_const hK.measure_lt_top.ne
  calc
    _ = ∫ x in K, ‖u x‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hzero x hx]).symm
    _ ≤ ∫ x in K, (1+‖u x‖ ^ p) := by
      apply integral_mono hi.norm.integrableOn (hI.add hpi.integrableOn)
      intro x
      change ‖u x‖ ≤ 1+‖u x‖ ^ p
      rcases le_total ‖u x‖ 1 with h|h
      · linarith [Real.rpow_nonneg (norm_nonneg (u x)) p]
      · have hle := Real.rpow_le_rpow_of_exponent_le h hp
        rw [Real.rpow_one] at hle
        linarith
    _ = volume.real K + ∫ x, ‖u x‖ ^ p := by
      rw [integral_add hI hpi.integrableOn, setIntegral_const,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun x => ‖u x‖ ^ p)
          (fun x hx => by simp [hzero x hx, hp0.ne'])]
      simp
    _ ≤ _ := add_le_add le_rfl hM

private lemma smooth_eq_swapped (φ : ContDiffBump (0 : Plane)) (u : Plane → ℝ) (x : Plane) :
    TrialMollification.smooth φ u x = ∫ t, φ.normed volume (x-t) * u t :=
  convolution_eq_swap (ContinuousLinearMap.lsmul ℝ ℝ)

private lemma smoothed_uniform_bounds (φ : ContDiffBump (0 : Plane)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (B : ℝ) (D : ℝ≥0), ∀ {u : Plane → ℝ}, Continuous u → HasCompactSupport u →
      (∫ t, ‖u t‖) ≤ M → (∀ x, ‖TrialMollification.smooth φ u x‖ ≤ B) ∧
      LipschitzWith D (TrialMollification.smooth φ u) := by
  obtain ⟨C,hC⟩ := (φ.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous φ.continuous_normed
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (φ.hasCompactSupport_normed (μ := volume))
    (φ.contDiff_normed (n := 1)) (by simp)
  refine ⟨C*M,L*⟨M,hM⟩,?_⟩
  intro u hu hc hI
  have hi : Integrable u := hu.integrable_of_hasCompactSupport hc
  have hj (x : Plane) : Integrable (fun t => φ.normed volume (x-t) * u t) :=
    hi.bdd_mul (φ.continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun t => hC _)
  constructor
  · intro x
    rw [smooth_eq_swapped]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, C * ‖u t‖ := by
        apply integral_mono (hj x).norm (hi.norm.const_mul _)
        intro t
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hI hC0
  · apply lipschitzWith_iff_dist_le_mul.2
    intro x y
    rw [dist_eq_norm, smooth_eq_swapped, smooth_eq_swapped, ← integral_sub (hj x) (hj y)]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, (L * dist x y) * ‖u t‖ := by
        apply integral_mono ((hj x).sub (hj y)).norm (hi.norm.const_mul _)
        intro t
        change ‖φ.normed volume (x-t) * u t - φ.normed volume (y-t) * u t‖ ≤ _
        rw [← sub_mul]
        apply (norm_mul_le _ _).trans
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [← dist_eq_norm, dist_sub_right] using hL.dist_le_mul (x-t) (y-t)
      _ ≤ _ := by
        rw [integral_const_mul]
        have := mul_le_mul_of_nonneg_left hI (mul_nonneg L.coe_nonneg (dist_nonneg (x := x) (y := y)))
        change (↑L * dist x y) * (∫ t, ‖u t‖) ≤ (↑L * M) * dist x y
        linarith only [this, mul_right_comm (L:ℝ) M (dist x y)]

private lemma totallyBounded_transfer {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (f : ℕ → A) (g : ℕ → B) {C : ℝ} (hC : 0 ≤ C) (hg : TotallyBounded (range g))
    (h : ∀ i j, dist (f i) (f j) ≤ C * dist (g i) (g j)) : TotallyBounded (range f) := by
  classical
  apply Metric.totallyBounded_iff.2
  intro ε hε
  have hpos : 0 < C+1 := by linarith
  obtain ⟨S,hS,hSf,hnet⟩ := Metric.finite_approx_of_totallyBounded hg _ (div_pos hε hpos)
  refine ⟨(fun b => f (invFun g b)) '' S, hSf.image _, ?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨b,hb,hnear⟩ := mem_iUnion₂.1 (hnet (mem_range_self i))
  refine mem_iUnion₂.2 ⟨_,mem_image_of_mem _ hb,?_⟩
  apply (h i _).trans_lt
  rw [invFun_eq (hS hb)]
  have hh := (lt_div_iff₀ hpos).1 (show dist (g i) b < ε/(C+1) from hnear)
  nlinarith [dist_nonneg (x := g i) (y := b)]

private lemma range_totallyBounded_Lp {q : ℝ≥0∞} [Fact (1 ≤ q)] {K : Set Plane}
    (hK : IsCompact K) {v : ℕ → Plane → ℝ} {D : ℝ≥0} (hv : ∀ n, LipschitzWith D (v n))
    (hs : ∀ n, tsupport (v n) ⊆ K) {B : ℝ} (hb : ∀ n x, ‖v n x‖ ≤ B)
    (hm : ∀ n, MemLp (v n) q volume) : TotallyBounded (range (fun n => (hm n).toLp (v n))) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let w (n : ℕ) : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => v n x, (hv n).continuous.comp continuous_subtype_val⟩
  have hw : TotallyBounded (range w) := by
    apply TotallyBounded.subset subset_closure
    apply IsCompact.totallyBounded
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0:ℝ) B) (isCompact_closedBall _ _)
    · rintro _ x ⟨n,rfl⟩
      simpa [mem_closedBall, w] using hb n x
    · apply (LipschitzWith.uniformEquicontinuous _ D _).equicontinuous
      rintro ⟨_,n,rfl⟩
      change LipschitzWith D (v n ∘ (Subtype.val : K → Plane))
      simpa only [mul_one] using (hv n).comp (isometry_subtype_coe.lipschitz)
  let χ := K.indicator fun _ => (1:ℝ)
  have hχ : MemLp χ q volume := memLp_indicator_const _ hK.measurableSet _ (Or.inr hK.measure_lt_top.ne)
  apply totallyBounded_transfer _ w (C := (eLpNorm χ q volume).toReal) ENNReal.toReal_nonneg hw
  intro i j
  have hpoint (x : Plane) : ‖(v i - v j) x‖ ≤ dist (w i) (w j) * ‖χ x‖ := by
    by_cases hx : x ∈ K
    · simp only [χ, indicator_of_mem hx, norm_one, mul_one, Pi.sub_apply, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := w i) (g := w j) ⟨x,hx⟩
    · have hn (n : ℕ) : v n x = 0 := notMem_support.mp (fun h => hx (hs n (subset_closure h)))
      simp [χ, hx, hn, Pi.sub_apply]
  rw [dist_edist, Lp.edist_toLp_toLp]
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all volume hpoint) q
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ.eLpNorm_ne_top) he
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg, mul_comm] using hr

theorem smooth_trials_lp_precompact {p M E : ℝ} (hp : 1 ≤ p) {K : Set Plane} (hK : IsCompact K)
    (u : ℕ → Plane → ℝ) (hu : ∀ n, ContDiff ℝ 1 (u n)) (hc : ∀ n, tsupport (u n) ⊆ K)
    (hm : ∀ n, (∫ x, ‖u n x‖ ^ p) ≤ M) (he : ∀ n, (∫ x, ‖fderiv ℝ (u n) x‖ ^ p) ≤ E) :
    ∃ (v : Plane → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ MemLp v (ENNReal.ofReal p) volume ∧
      Tendsto (fun n => lpNorm (u (σ n) - v) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let q := ENNReal.ofReal p
  let : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hM : 0 ≤ M := (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _).trans (hm 0)
  have hE : 0 ≤ E := (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _).trans (he 0)
  have hcs (n) : HasCompactSupport (u n) := hK.of_isClosed_subset isClosed_closure (hc n)
  have hmu (n) : MemLp (u n) q volume := (hu n).continuous.memLp_of_hasCompactSupport (hcs n)
  let U (n : ℕ) := (hmu n).toLp (u n)
  have hTB : TotallyBounded (range U) := by
    apply Metric.totallyBounded_iff.2
    intro ε hε
    let A := E ^ p⁻¹
    have hA : 0 ≤ A := Real.rpow_nonneg hE _
    let r := (ε/2)/(A+1)
    have hr : 0 < r := div_pos (half_pos hε) (by linarith)
    let φ : ContDiffBump (0 : Plane) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    let v n := TrialMollification.smooth φ (u n)
    have hcv n : Continuous (v n) := (TrialMollification.contDiff_smooth φ (hu n).continuous).continuous
    have hsv n : tsupport (v n) ⊆ cthickening φ.rOut K :=
      (TrialMollification.tsupport_smooth_subset φ (u n)).trans (cthickening_subset_of_subset _ (hc n))
    have hcv' n : HasCompactSupport (v n) := hK.cthickening.of_isClosed_subset isClosed_closure (hsv n)
    have hmv n : MemLp (v n) q volume := (hcv n).memLp_of_hasCompactSupport (hcv' n)
    let V (n : ℕ) := (hmv n).toLp (v n)
    have hL1 n := norm_integral_of_common_support hK hp (hu n).continuous (hc n) (hm n)
    obtain ⟨B,D,hD⟩ := smoothed_uniform_bounds φ (add_nonneg measureReal_nonneg hM)
    have hV : TotallyBounded (range V) := range_totallyBounded_Lp hK.cthickening
      (fun n => (hD (hu n).continuous (hcs n) (hL1 n)).2) hsv
      (fun n => (hD (hu n).continuous (hcs n) (hL1 n)).1) hmv
    have hclose n : dist (V n) (U n) < ε/2 := by
      have hloc := (smooth_energy_error hp (hu n) (hcs n) φ).trans
        (mul_le_mul_of_nonneg_left (he n) (Real.rpow_nonneg φ.rOut_pos.le p))
      have hroot := Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p)
        hloc (inv_nonneg.mpr hp0.le)
      rw [Real.mul_rpow (Real.rpow_nonneg φ.rOut_pos.le _) hE, ← Real.rpow_mul φ.rOut_pos.le,
        mul_inv_cancel₀ hp0.ne', Real.rpow_one] at hroot
      rw [dist_eq_norm]
      change ‖(hmv n).toLp (v n) - (hmu n).toLp (u n)‖ < ε/2
      rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm ((hmv n).sub (hmu n)).1,
        lpNorm_eq_integral_norm_rpow_toReal (by simp [q,hp0]) (by simp [q]) ((hmv n).sub (hmu n)).1]
      simp only [q,ENNReal.toReal_ofReal hp0.le,Pi.sub_apply]
      apply hroot.trans_lt
      change r*A < ε/2
      have hscale : r*(A+1) = ε/2 := div_mul_cancel₀ _ (by linarith)
      linarith
    obtain ⟨S,hS,hnet⟩ := Metric.totallyBounded_iff.1 hV _ (half_pos hε)
    refine ⟨S,hS,?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨a,ha,hnear⟩ := mem_iUnion₂.1 (hnet (mem_range_self n))
    refine mem_iUnion₂.2 ⟨a,ha,?_⟩
    change dist (U n) a < ε
    have hh : dist (V n) a < ε/2 := hnear
    have hh' := hclose n
    rw [dist_comm] at hh'
    linarith [dist_triangle (U n) (V n) a]
  have hcompact := hTB.closure.isCompact_of_isComplete isClosed_closure.isComplete
  obtain ⟨v,_,σ,hσ,hlim⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨v,σ,hσ,Lp.memLp v,?_⟩
  have hz := (tendsto_iff_dist_tendsto_zero.1 hlim)
  apply hz.congr
  intro n
  have hv : (Lp.memLp v).toLp (v : Plane → ℝ) = v := by simp
  change dist (U (σ n)) v = _
  conv_lhs => rw [← hv, dist_eq_norm]
  change ‖(hmu _).toLp _ - (Lp.memLp v).toLp _‖ = _
  rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm ((hmu _).sub (Lp.memLp v)).1]

theorem smooth_trials_precompact_toLp {p M E : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p)
    {K : Set Plane} (hK : IsCompact K) (u : ℕ → Plane → ℝ)
    (hu : ∀ n, ContDiff ℝ 1 (u n)) (hc : ∀ n, tsupport (u n) ⊆ K)
    (hm : ∀ n, (∫ x, ‖u n x‖ ^ p) ≤ M) (he : ∀ n, (∫ x, ‖fderiv ℝ (u n) x‖ ^ p) ≤ E)
    (hLp : ∀ n, MemLp (u n) (ENNReal.ofReal p) volume) :
    ∃ (V : Lp ℝ (ENNReal.ofReal p) volume) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n => (hLp (σ n)).toLp (u (σ n))) atTop (𝓝 V) := by
  obtain ⟨v,σ,hσ,hv,hlim⟩ := smooth_trials_lp_precompact hp hK u hu hc hm he
  refine ⟨hv.toLp v,σ,hσ,tendsto_iff_dist_tendsto_zero.2 (hlim.congr fun n => ?_)⟩
  rw [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm ((hLp _).sub hv).1]

end BlaschkeLebesgue.RellichCompactness

end

section

open Set Function Filter MeasureTheory Metric

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.SymmetricMinimizers

theorem normalize_smooth_trial {K : Set Plane} (hK : IsCompact K) {p a : ℝ} (hp : 0 < p)
    {f : Plane → ℝ} (hn : f ≠ 0) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ interior K)
    (hqa : (∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p) < a) :
    ∃ s : ℝ, 0 < s ∧ ContDiff ℝ ∞ (s • f) ∧ tsupport (s • f) ⊆ interior K ∧
      energy p volume (s • f) = 1 ∧ energy p volume (fderiv ℝ (s • f)) < a := by
  let m := energy p volume f
  let e := energy p volume (fderiv ℝ f)
  have hmass : 0 < m := by
    simpa [m,energy,Real.norm_eq_abs] using smoothRayleigh_den_pos hf
      (hK.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)) hn hp
  have hq' : e/m < a := by simpa [e,m,energy,Real.norm_eq_abs] using hqa
  let s := m^(-(p⁻¹))
  have hspos : 0 ≤ s := Real.rpow_nonneg hmass.le _
  have hsp : s^p = m⁻¹ := by
    rw [show s=m^(-(p⁻¹)) from rfl,← Real.rpow_mul hmass.le,
      neg_mul,inv_mul_cancel₀ hp.ne',Real.rpow_neg_one]
  have hscale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Plane → E) :
      energy p volume (s • v) = s^p*energy p volume v := by
    unfold energy
    simp only [Pi.smul_apply, norm_smul_of_nonneg hspos, Real.mul_rpow hspos (norm_nonneg _),
      integral_const_mul]
  let g := s • f
  have hg (x : Plane) : fderiv ℝ g x = s • fderiv ℝ f x :=
    ((hf.differentiable (by simp) x).hasFDerivAt.const_smul s).fderiv
  refine ⟨s,Real.rpow_pos_of_pos hmass _,hf.const_smul s, ?_, ?_, ?_⟩
  · exact (closure_minimal (fun x hx => subset_closure (show x ∈ Function.support f by
      contrapose! hx
      simp [Function.mem_support] at hx ⊢
      simp [hx])) (isClosed_tsupport f)).trans hs
  · rw [hscale f,hsp,← show m = energy p volume f from rfl,inv_mul_cancel₀ hmass.ne']
  · change energy p volume (fderiv ℝ g) < a
    rw [show fderiv ℝ g = s • fderiv ℝ f from funext hg,hscale (fderiv ℝ f),hsp]
    simpa only [div_eq_inv_mul] using hq'

theorem exists_symmetric_minimizing_sequence {G : Type*} [Group G] [Fintype G]
    (L : G →* (Plane ≃ₗᵢ[ℝ] Plane)) {K : Set Plane} (hK : IsCompact K)
    (hi : (interior K).Nonempty) (hL : ∀ g, (L g) ⁻¹' K = K) {p : ℝ} (hp : 1 < p) :
    ∃ f : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧
      energy p volume (f n) = 1 ∧ (∀ x, 0 ≤ f n x) ∧ (∀ g x, f n (L g x) = f n x)) ∧
      Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)) := by
  let a (n : ℕ) := firstEigenvalue K p + 1/((n:ℝ)+1)
  have H n := SymmetricTrials.exists_nonnegative_invariant_trial L hK hi hL hp
    (show firstEigenvalue K p < a n from lt_add_of_pos_right _ (by positivity))
  choose f hn hf hs hpos hinv hq using H
  choose s hsn hsf hss hsm hse using
    (fun n => normalize_smooth_trial hK (zero_lt_one.trans hp) (hn n) (hf n) (hs n) (hq n))
  refine ⟨fun n => s n • f n, fun n => ⟨hsf n,hss n,hsm n,?_,?_⟩, ?_⟩
  · exact fun x => mul_nonneg (hsn n).le (hpos n x)
  · exact fun g x => congrArg (fun t => s n • t) (hinv n g x)
  · have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hlim.const_add (firstEigenvalue K p)) _ (fun n => (hse n).le)
    intro n
    simpa only [hsm n,mul_one] using MinimizingTrials.eigenvalue_mul_mass hK (hsf n) (hss n)
      (zero_lt_one.trans hp)

theorem exists_nonnegative_minimizing_sequence {K : Set Plane} (hK : IsCompact K)
    (hi : (interior K).Nonempty) {p : ℝ} (hp : 1 < p) :
    ∃ f : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧
      energy p volume (f n) = 1 ∧ ∀ x, 0 ≤ f n x) ∧
      Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)) := by
  obtain ⟨f,hf,hlim⟩ := exists_symmetric_minimizing_sequence
    (1 : Unit →* (Plane ≃ₗᵢ[ℝ] Plane)) hK hi (fun _ => rfl) hp
  exact ⟨f, fun n => ⟨(hf n).1,(hf n).2.1,(hf n).2.2.1,(hf n).2.2.2.1⟩,hlim⟩

lemma exists_ae_subseq {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 0 < p)
    {f : ℕ → Plane → F} {v : Plane → F} (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume)
    (hv : MemLp v (ENNReal.ofReal p) volume)
    (hlim : Tendsto (fun n => lpNorm (f n - v) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x, Tendsto (fun n => f (σ n) x) atTop (𝓝 (v x)) := by
  apply TendstoInMeasure.exists_seq_tendsto_ae
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal p) (by simp [hp])
    (fun n => (hf n).1) hv.1
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  rw [ENNReal.ofReal_zero] at h
  apply h.congr
  intro n
  change ENNReal.ofReal (lpNorm _ _ _) = _
  rw [← toReal_eLpNorm ((hf n).sub hv).1, ENNReal.ofReal_toReal ((hf n).sub hv).eLpNorm_ne_top]

theorem nonnegative_lp_limit {p : ℝ} (hp : 0 < p) {f : ℕ → Plane → ℝ} {v : Plane → ℝ}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume) (hv : MemLp v (ENNReal.ofReal p) volume)
    (hn : ∀ n x, 0 ≤ f n x)
    (hlim : Tendsto (fun n => lpNorm (f n - v) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    ∀ᵐ x, 0 ≤ v x := by
  obtain ⟨σ,_,hs⟩ := exists_ae_subseq hp hf hv hlim
  filter_upwards [hs] with x hx
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hx (fun n => hn (σ n) x)

end BlaschkeLebesgue.SymmetricMinimizers

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.ShapeVariation

theorem norm_control {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {q : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) {f : Plane → E} {g : Plane → F}
    (hf : MemLp f q volume) (hg : AEStronglyMeasurable g volume)
    (hb : ∀ᵐ x, ‖g x‖ ≤ C*‖f x‖) : lpNorm g q volume ≤ C*lpNorm f q volume := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := g) (g := f) hb q)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,toReal_eLpNorm hf.1,toReal_eLpNorm hg] using h

theorem small_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p C : ℝ}
    (hp : 0 < p) (a : ℕ → Plane → ℝ) (ha : ∀ n, AEStronglyMeasurable (a n) volume)
    (hb : ∀ n x, ‖a n x‖ ≤ C) (hz : ∀ᵐ x, Tendsto (fun n => a n x) atTop (𝓝 0))
    (G : Plane → E) (hG : MemLp G (ENNReal.ofReal p) volume) :
    Tendsto (fun n => lpNorm (fun x => a n x • G x) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ∫ x, ‖a n x • G x‖^p) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (fun x => C^p*‖G x‖^p)
      (fun n => (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable ((ha n).smul hG.1).norm) ((energy_integrable hp hG).const_mul (C^p))
      (fun n => Eventually.of_forall fun x => (show ‖‖a n x • G x‖^p‖ ≤ C^p*‖G x‖^p by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),norm_smul,
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hb n x) hp.le)
          (Real.rpow_nonneg (norm_nonneg _) _)))
      (f := fun _ => (0:ℝ)) (hz.mono fun x hx => by
        simpa only [Pi.smul_apply',zero_smul,norm_zero,Real.zero_rpow hp.ne'] using
          ((hx.smul_const (G x)).norm.rpow_const (p := p) (Or.inr hp.le)))
    simpa only [Pi.smul_apply',integral_zero] using H
  have H := hlim.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.mpr hp.le))
  rw [Real.zero_rpow (inv_ne_zero hp.ne')] at H
  apply H.congr
  intro n
  change _ = lpNorm (a n • G) (ENNReal.ofReal p) volume
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) (by simp) ((ha n).smul hG.1),
    ENNReal.toReal_ofReal hp.le]
  rfl

theorem zeroTrace_comp_of_approx {K : Set Plane} {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hm : MemLp u (ENNReal.ofReal p) volume)
    (hG : MemLp G (ENNReal.ofReal p) volume) (f : ℕ → Plane → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hcpt : ∀ n, HasCompactSupport (f n))
    (hu : Tendsto (fun n => lpNorm (f n-u) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hg : Tendsto (fun n => lpNorm (fderiv ℝ (f n)-G) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0) {C : ℝ≥0} (hB : ∀ t, ‖deriv F t‖ ≤ C)
    (hsupp : ∀ n, tsupport (F ∘ f n) ⊆ interior K) :
    ZeroTraceTrial K p (F ∘ u) (fun x => deriv F (u x) • G x) := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have hp0 := zero_lt_one.trans_le hp
  have hfm (n : ℕ) : MemLp (f n) q volume := (hf n).continuous.memLp_of_hasCompactSupport (hcpt n)
  have hgm (n : ℕ) : MemLp (fderiv ℝ (f n)) q volume :=
    ((hf n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hcpt n).fderiv ℝ)
  obtain ⟨σ,hσ,hae⟩ := SymmetricMinimizers.exists_ae_subseq hp0 hfm hm hu
  have hFd : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hLip : LipschitzWith C F := lipschitzWith_of_nnnorm_deriv_le (hF.differentiable (by simp))
    (fun t => by exact_mod_cast hB t)
  have hL (s t : ℝ) : ‖F s-F t‖ ≤ C*‖s-t‖ := by simpa only [← dist_eq_norm] using hLip.dist_le_mul s t
  have hval : MemLp (F ∘ u) q volume := hm.of_le_mul (hF.continuous.comp_aestronglyMeasurable hm.1)
    (.of_forall fun x => by simpa only [h0,sub_zero,comp_apply] using hL (u x) 0)
  have hweight := hFd.comp_aestronglyMeasurable hm.1
  have hgrad : MemLp (fun x => deriv F (u x) • G x) q volume := hG.of_le_mul (hweight.smul hG.1)
    (.of_forall fun x => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  have hdiff (i : ℕ) (x : Plane) : fderiv ℝ (F ∘ f i) x = deriv F (f i x) • fderiv ℝ (f i) x :=
    (((hF.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x
      ((hf i).differentiable (by simp) x).hasFDerivAt).fderiv
  refine ⟨hval,hgrad,fun n => F ∘ f (σ n),fun n => ⟨hF.comp (hf _),hsupp _⟩,?_,?_⟩
  · apply squeeze_zero (fun _ => lpNorm_nonneg)
      (g := fun n => (C:ℝ)*lpNorm (f (σ n)-u) q volume)
      (fun n => norm_control C.coe_nonneg ((hfm _).sub hm)
        ((hF.continuous.comp_aestronglyMeasurable (hfm _).1).sub hval.1) (.of_forall fun x => hL _ _))
    simpa only [Function.comp_apply,q,mul_zero] using (hu.comp hσ.tendsto_atTop).const_mul (C:ℝ)
  · let D (n : ℕ) := fderiv ℝ (f (σ n))
    let a (n : ℕ) (x : Plane) := deriv F (f (σ n) x)
    let b (x : Plane) := deriv F (u x)
    let P (n : ℕ) (x : Plane) := a n x • (D n x-G x)
    let S (n : ℕ) (x : Plane) := (a n x-b x) • G x
    have ham (n : ℕ) : AEStronglyMeasurable (a n) volume :=
      hFd.comp_aestronglyMeasurable (hfm _).1
    have hdist (n : ℕ) : lpNorm (P n) q volume ≤ (C:ℝ)*lpNorm (D n-G) q volume :=
      norm_control C.coe_nonneg ((hgm _).sub hG) ((ham n).smul ((hgm _).sub hG).1)
        (.of_forall fun x => by change ‖a n x • (D n x-G x)‖ ≤ _; rw [norm_smul]
                                exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    have hpm (n : ℕ) : MemLp (P n) q volume := ((hgm (σ n)).sub hG).of_le_mul
      ((ham n).smul ((hgm _).sub hG).1) (.of_forall fun x => by
        rw [show P n x = a n x • (D n x-G x) from rfl,norm_smul]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    have hrem := small_scalar hp0
      (fun n x => a n x-b x) (fun n => (ham n).sub hweight)
      (fun n x => (norm_sub_le _ _).trans (add_le_add (hB _) (hB _)))
      (hae.mono fun x hx => by simpa only [a,b,Function.comp_apply,sub_self] using ((hFd.tendsto _).comp hx).sub_const (b x)) G hG
    have hleft : Tendsto (fun n => lpNorm (P n) q volume) atTop (𝓝 0) :=
      squeeze_zero (fun _ => lpNorm_nonneg) hdist (by
        simpa only [D,q,Function.comp_apply,mul_zero] using (hg.comp hσ.tendsto_atTop).const_mul (C:ℝ))
    apply squeeze_zero (fun _ => lpNorm_nonneg)
      (g := fun n => lpNorm (P n) q volume+lpNorm (S n) q volume)
    · intro n
      have he : fderiv ℝ (F ∘ f (σ n))-(fun x => deriv F (u x) • G x) = P n+S n := by
        funext x
        change fderiv ℝ (F ∘ f (σ n)) x-b x • G x = a n x • (D n x-G x)+(a n x-b x) • G x
        rw [hdiff,smul_sub,sub_smul (a n x) (b x) (G x)]
        dsimp [D,a,b]
        abel
      rw [he]
      exact lpNorm_add_le (hpm n) hq
    · simpa only [add_zero] using hleft.add hrem

theorem ZeroTraceTrial.smooth_comp {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0) {C : ℝ≥0}
    (hB : ∀ t, ‖deriv F t‖ ≤ C) :
    ZeroTraceTrial K p (F ∘ u) (fun x => deriv F (u x) • G x) := by
  obtain ⟨hm,hG,f,hf,hu,hg⟩ := hu
  apply zeroTrace_comp_of_approx hp hm hG f (fun n => (hf n).1)
    (fun n => hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.trans interior_subset)) hu hg hF h0 hB
  exact fun n => (tsupport_comp_subset h0 _).trans (hf n).2

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Metric OMA.S_arxiv_2011_07244

open OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.Caps

def IsEquilateralFrame (a : Fin 3 → Plane) : Prop :=
  (∀ i, ‖a i‖ = 1) ∧ (∀ i j, i ≠ j → dist (a i) (a j) = Real.sqrt 3)

def radialCaps (r : ℝ) (u : Fin 3 → Plane) : Set Plane :=
  capBody 0 r (fun i => (1 - r) • u i)

theorem minRadius_pos : 0 < 1 - 1 / Real.sqrt 3 := by
  have hs : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by linarith))

end BlaschkeLebesgue.Caps

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.H2Endpoints

theorem disk_sector {a b c z x : Plane} {l n : ℝ}
    (ha : dist a c = 1) (hb : dist b c = 1)
    (haz : a ∈ closedBall z 1) (hbz : b ∈ closedBall z 1)
    (hx : x ∈ closedBall c 1) (hl : 0 ≤ l) (hn : 0 ≤ n) (hs : 1 ≤ l+n)
    (hcomb : x-c = l • (a-c) + n • (b-c)) : x ∈ closedBall z 1 := by
  have endpt {y : Plane} (hy : dist y c = 1) (hyz : y ∈ closedBall z 1) :
      ‖z-c‖^2 ≤ 2 * inner ℝ (y-c) (z-c) := by
    rw [dist_eq_norm] at hy
    have h : ‖(y-c)-(z-c)‖ ≤ 1 := by simpa [dist_eq_norm, sub_sub_sub_cancel_right] using mem_closedBall.mp hyz
    have he := norm_sub_square (y-c) (z-c)
    rw [hy] at he
    nlinarith only [he, sq_le_sq' (by linarith [norm_nonneg ((y-c)-(z-c))]) h]
  have hp := mul_le_mul_of_nonneg_left (endpt ha haz) hl
  have hq := mul_le_mul_of_nonneg_left (endpt hb hbz) hn
  have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖z-c‖)
  have he := norm_sub_square (x-c) (z-c)
  rw [sub_sub_sub_cancel_right] at he
  have hdir : inner ℝ (x-c) (z-c) = l * inner ℝ (a-c) (z-c) + n * inner ℝ (b-c) (z-c) := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hdir] at he
  have hx' : ‖x-c‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hx
  change dist x z ≤ 1
  rw [dist_eq_norm]
  nlinarith only [hp,hq,hh,he,sq_le_sq' (by linarith [norm_nonneg (x-c)]) hx', sq_nonneg (‖x-z‖-1)]

theorem frame_inner {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) {i j : Fin 3} (hij : i ≠ j) :
    inner ℝ (u i) (u j) = -(1/2) := by
  have h := norm_sub_square (u i) (u j)
  rw [← dist_eq_norm, hu.2 _ _ hij, Real.sq_sqrt (by norm_num), hu.1, hu.1] at h
  linarith

theorem frame_third {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) : u 2 = -(u 0) - u 1 := by
  have hd (i : Fin 3) : inner ℝ (u i) (u i) = 1 := by rw [real_inner_self_eq_norm_sq, hu.1]; norm_num
  have h : u 0 + u 1 + u 2 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_add_left, inner_add_right, hd, frame_inner hu (show (0:Fin 3) ≠ 1 by decide),
      frame_inner hu (show (1:Fin 3) ≠ 0 by decide), frame_inner hu (show (0:Fin 3) ≠ 2 by decide),
      frame_inner hu (show (2:Fin 3) ≠ 0 by decide), frame_inner hu (show (1:Fin 3) ≠ 2 by decide),
      frame_inner hu (show (2:Fin 3) ≠ 1 by decide)]
    norm_num
  linear_combination (norm := abel) h

private theorem frame_basis {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) :
    LinearIndependent ℝ ![u 0, u 1] := by
  rw [linearIndependent_fin2]
  change u 1 ≠ 0 ∧ ∀ s : ℝ, s • u 1 ≠ u 0
  constructor
  · intro h
    simpa [h] using hu.1 1
  · intro s h
    have h10 := congrArg (fun x => inner ℝ x (u 1)) h
    have h00 := congrArg (fun x => inner ℝ x (u 0)) h
    change inner ℝ (s • u 1) (u 1) = inner ℝ (u 0) (u 1) at h10
    change inner ℝ (s • u 1) (u 0) = inner ℝ (u 0) (u 0) at h00
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu.1, frame_inner hu (by decide)] at h10
    rw [real_inner_smul_left, frame_inner hu (by decide), real_inner_self_eq_norm_sq, hu.1] at h00
    linarith

theorem frame_wedge_cover {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (x : Plane) :
    ∃ (i j : Fin 3) (l n : ℝ), i ≠ j ∧ 0 ≤ l ∧ 0 ≤ n ∧ x = l • u i - n • u j := by
  have hsp := (frame_basis hu).span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])
  rw [Matrix.range_cons_cons_empty] at hsp
  obtain ⟨s,t,h⟩ := Submodule.mem_span_pair.mp (show x ∈ Submodule.span ℝ {u 0,u 1} from hsp ▸ Submodule.mem_top)
  have h2 := frame_third hu
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rcases le_total t s with hc | hc
    · exact ⟨0,2,s-t,t,by decide,by linarith,ht,by rw [← h,h2]; module⟩
    · exact ⟨1,2,t-s,s,by decide,by linarith,hs,by rw [← h,h2]; module⟩
  · exact ⟨0,1,s,-t,by decide,hs,by linarith,by rw [← h]; module⟩
  · exact ⟨1,0,t,-s,by decide,ht,by linarith,by rw [← h]; module⟩
  · rcases le_total t s with hc | hc
    · exact ⟨2,1,-s,s-t,by decide,by linarith,by linarith,by rw [← h,h2]; module⟩
    · exact ⟨2,0,-t,t-s,by decide,by linarith,by linarith,by rw [← h,h2]; module⟩

open MeasureTheory Filter

open scoped Topology ContDiff

theorem radialCaps_subset_outer {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : ∀ i, ‖u i‖ = 1) : radialCaps r u ⊆ closedBall 0 (1-r) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  by_contra h
  have hR : 0 ≤ 1-r := by linarith
  have hn : 1-r < ‖x‖ := by simpa [mem_closedBall] using h
  have hp : 0 < ‖x‖ := by linarith
  let n := ‖x‖⁻¹ • x
  have hnu : ‖n‖ = 1 := by simp [n, norm_smul_of_nonneg (inv_nonneg.mpr hp.le),hp.ne']
  have hnx : ‖x‖ • n = x := by simp [n, smul_smul, hp.ne']
  let z := -(r • n)
  have hz : dist (0:Plane) z = r := by simp [z,norm_smul_of_nonneg hr,hnu]
  have hxo (y : Plane) (hy : ‖y‖ ≤ 1-r) : y ∈ closedBall z 1 := by
    apply mem_closedBall.mpr
    have d := dist_triangle y 0 z
    rw [hz,dist_zero_right] at d
    linarith
  have hbad := hi z (fun y hy => hxo y (by have hyy := mem_closedBall.mp hy; rw [dist_zero_right] at hyy; linarith))
    (hxo _ (by simp [norm_smul_of_nonneg hR,hu]))
  have he : x-z = (‖x‖+r) • n := by rw [add_smul,hnx]; dsimp [z]; abel
  change dist x z ≤ 1 at hbad
  rw [dist_eq_norm,he,norm_smul_of_nonneg (add_nonneg hp.le hr),hnu,mul_one] at hbad
  linarith

end BlaschkeLebesgue.H2Endpoints

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints

namespace BlaschkeLebesgue.CircularHexagons

def spindle (a b : Plane) : Set Plane :=
  {x | ∀ z, a ∈ closedBall z 1 → b ∈ closedBall z 1 → x ∈ closedBall z 1}

def radialFan (a b : Plane) : Set Plane := convexHull ℝ (insert 0 (spindle a b))

def circularHexagon (r : ℝ) (u : Fin 3 → Plane) : Set Plane :=
  {x | ∃ i j, i ≠ j ∧ x ∈ radialFan ((1-r) • u i) ((-r) • u j)}

theorem spindle_subset_fan (a b : Plane) : spindle a b ⊆ radialFan a b :=
  (subset_insert _ _).trans (subset_convexHull _ _)

theorem fan_subset_disk {a b z : Plane} (h0 : (0:Plane) ∈ closedBall z 1)
    (ha : a ∈ closedBall z 1) (hb : b ∈ closedBall z 1) : radialFan a b ⊆ closedBall z 1 :=
  convexHull_min (insert_subset h0 (fun _ hx => hx z ha hb)) (convex_closedBall z 1)

theorem hexagon_subset_radialCaps {r : ℝ} (hr : 0 ≤ r) {u : Fin 3 → Plane}
    (hu : ∀ i, ‖u i‖ = 1) : circularHexagon r u ⊆ radialCaps r u := by
  rintro x ⟨i,j,_,hx⟩
  apply mem_iUnion.mpr
  refine ⟨i, fun z hz ha => fan_subset_disk (hz (mem_closedBall_self hr)) ha (hz ?_) hx⟩
  simp [mem_closedBall,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu]

theorem triangle_subset_fan {a b : Plane} {l n : ℝ} (hl : 0 ≤ l) (hn : 0 ≤ n) (hs : l+n ≤ 1) :
    l • a + n • b ∈ radialFan a b := by
  apply mem_convexHull_of_exists_fintype ![1-l-n,l,n] ![0,a,b]
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i; fin_cases i
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (fun _ ha _ => ha : a ∈ spindle a b)
    · exact mem_insert_of_mem _ (fun _ _ hb => hb : b ∈ spindle a b)
  · simp [Fin.sum_univ_three]

theorem image_spindle (e : Plane ≃ₗᵢ[ℝ] Plane) (a b : Plane) :
    e '' spindle a b = spindle (e a) (e b) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [Set.mem_image,e.injective.eq_iff,exists_eq_right]
  constructor
  · intro h z ha hb
    obtain ⟨z,rfl⟩ := e.surjective z
    simp only [mem_closedBall,e.dist_map] at ha hb ⊢
    exact h z ha hb
  · intro h z ha hb
    have h' := h (e z) (by simpa only [mem_closedBall,e.dist_map] using ha) (by simpa only [mem_closedBall,e.dist_map] using hb)
    simpa only [mem_closedBall,e.dist_map] using h'

theorem image_radialFan (e : Plane ≃ₗᵢ[ℝ] Plane) (a b : Plane) :
    e '' radialFan a b = radialFan (e a) (e b) := by
  unfold radialFan
  calc
    _ = convexHull ℝ (e '' insert 0 (spindle a b)) := e.toLinearEquiv.toLinearMap.image_convexHull _
    _ = _ := by rw [image_insert_eq, e.map_zero,image_spindle]

end BlaschkeLebesgue.CircularHexagons

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

namespace BlaschkeLebesgue.CircularSectors

def wedge (a b : Plane) : Set Plane := {x | ∃ l n : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ x = l • a + n • b}

def point (e f : Plane) (s t : ℝ) : Plane := s • e + t • f

theorem inner_point {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2)
    (a b c d : ℝ) : inner ℝ (point e f a b) (point e f c d) = a*c+b*d+(a*d+b*c)/2 := by
  have hfe : inner ℝ f e = 1/2 := (real_inner_comm ..).trans hef
  simp only [point,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he,hf,hef,hfe]
  ring

theorem point_sub (e f : Plane) (a b c d : ℝ) :
    point e f a b - point e f c d = point e f (a-c) (b-d) := by dsimp [point]; module

private theorem radial_coeff_le {a b c x : Plane} {l n : ℝ}
    (hn : 0 ≤ n) (hx : x ∈ closedBall c 1) (ha : dist a c = 1)
    (hapos : 0 < inner ℝ a (a-c)) (hbpos : 0 ≤ inner ℝ b (a-c))
    (hc : x = l • a + n • b) : l ≤ 1 := by
  have hxc : ‖x-c‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hx
  have hac : ‖a-c‖ = 1 := by simpa [dist_eq_norm] using ha
  have hh := real_inner_le_norm (x-c) (a-c)
  rw [hac,mul_one] at hh
  replace hh := hh.trans hxc
  have he : x-c = (l-1) • a + n • b + (a-c) := by rw [hc]; module
  rw [he,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hac] at hh
  by_contra! h
  nlinarith only [hh,mul_pos (sub_pos.mpr h) hapos,mul_nonneg hn hbpos]

theorem wedge_disk_subset_fan {a b c : Plane} {k m : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hc : c = (-k) • a + (-m) • b) (ha : dist a c = 1) (hb : dist b c = 1)
    (haPos : 0 < inner ℝ a (a-c)) (hab : 0 ≤ inner ℝ a (b-c))
    (hbPos : 0 < inner ℝ b (b-c)) (hba : 0 ≤ inner ℝ b (a-c)) :
    wedge a b ∩ closedBall c 1 ⊆ radialFan a b := by
  rintro x ⟨⟨l,n,hl,hn,hx⟩,hD⟩
  by_cases hs : l+n ≤ 1
  · exact hx ▸ triangle_subset_fan hl hn hs
  apply spindle_subset_fan
  intro z haz hbz
  have hl1 := radial_coeff_le hn hD ha haPos hba hx
  have hn1 := radial_coeff_le hl hD hb hbPos hab (hx.trans (add_comm ..))
  let D := 1+k+m
  have hden : 0 < D := by dsimp [D]; linarith
  let s := (l*(1+m)+k*(1-n))/D
  let t := (n*(1+k)+m*(1-l))/D
  have hs' : 0 ≤ s := div_nonneg (by positivity [sub_nonneg.mpr hn1]) hden.le
  have ht' : 0 ≤ t := div_nonneg (by positivity [sub_nonneg.mpr hl1]) hden.le
  have hst : 1 ≤ s+t := by dsimp [s,t]; rw [← add_div,le_div_iff₀ hden]; dsimp [D]; linarith
  apply disk_sector ha hb haz hbz hD hs' ht' hst
  have hsc : l+k = (1+k)*s + k*t := by dsimp [s,t]; field_simp; dsimp [D]; ring
  have htc : n+m = m*s + (1+m)*t := by dsimp [s,t]; field_simp; dsimp [D]; ring
  calc
    x-c = (l+k) • a + (n+m) • b := by rw [hx,hc]; module
    _ = _ := by rw [hsc,htc,hc]; module

def chordSq (R r : ℝ) : ℝ := R^2 + r^2 - R*r

noncomputable def arcOffset (R r : ℝ) : ℝ := Real.sqrt ((1-chordSq R r/4)/(3*chordSq R r))

noncomputable def arcCenter (R r : ℝ) (e f : Plane) : Plane :=
  point e f (R/2-arcOffset R r*(2*r-R)) (r/2-arcOffset R r*(2*R-r))

private lemma offset_sign {x y d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hbound : d ≤ 2*y-x) (hD : d = chordSq x y) (ht2 : 3*d*t^2 = 1-d/4) :
    x/2 ≤ t*(2*y-x) := by
  have hpos : 0 ≤ 2*y-x := hd.le.trans hbound
  apply (sq_le_sq₀ (by positivity) (mul_nonneg ht hpos)).mp
  apply (mul_le_mul_iff_right₀ (show 0 < 12*d by positivity)).mp
  calc
    12*d*(x/2)^2 = 3*d*x^2 := by ring
    _ ≤ 3*d*x^2 + 4*((2*y-x)-d)*((2*y-x)+d) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg hpos hd.le)]
    _ = (4-d)*(2*y-x)^2 := by rw [hD]; dsimp [chordSq]; ring
    _ = 12*d*(t*(2*y-x))^2 := by linear_combination (norm := ring) -4*(2*y-x)^2*ht2

theorem arc_center_geometry {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2)
    {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) :
    let R := 1-r
    let c := arcCenter R r e f
    dist (R • e) c = 1 ∧ dist (r • f) c = 1 ∧
      ∃ k m : ℝ, 0 ≤ k ∧ 0 ≤ m ∧ c = point e f (-k) (-m) := by
  let R := 1-r
  let d := chordSq R r
  let t := arcOffset R r
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  have hsum : R+r=1 := by dsimp [R]; ring
  have hd : 0 < d := by dsimp [d,chordSq]; nlinarith only [sq_nonneg (R-r),mul_pos hR hr]
  have hd1 : d ≤ 1 := by dsimp [d,chordSq,R]; nlinarith [mul_nonneg hr.le hR.le,show r*(1-r) ≥ 0 from mul_nonneg hr.le hR.le]
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : 3*d*t^2 = 1-d/4 := by
    have heq : t^2 = (1-d/4)/(3*d) := Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    rw [heq]; field_simp
  have hRs : R^2 ≤ 1/3 := by
    have hR' : R ≤ 1/Real.sqrt 3 := by dsimp [R]; linarith
    calc R^2 ≤ (1/Real.sqrt 3)^2 := (sq_le_sq₀ hR.le (by positivity)).mpr hR'
         _ = _ := by norm_num [div_pow,Real.sq_sqrt]
  have hrs : r^2 ≤ 1/3 := by nlinarith only [(sq_le_sq₀ hr.le (by norm_num : 0 ≤ (1/2:ℝ))).mpr hhi]
  have hk := offset_sign hd ht hR.le (show d ≤ 2*r-R by dsimp [d,chordSq,R] at *; nlinarith only [hRs]) rfl ht2
  have hm := offset_sign hd ht hr.le (show d ≤ 2*R-r by dsimp [d,chordSq,R]; nlinarith only [hrs])
    (show d=chordSq r R by dsimp [d,chordSq]; ring) ht2
  change dist (R • e) _ = 1 ∧ dist (r • f) _ = 1 ∧ _
  let k := t*(2*r-R)-R/2
  let m := t*(2*R-r)-r/2
  have hc : arcCenter R r e f = point e f (-k) (-m) := by dsimp [arcCenter,k,m,t]; congr 1 <;> ring
  have hdist (x y : ℝ) : dist (point e f x y) (arcCenter R r e f)^2 =
      (x+k)^2 + (y+m)^2 + (x+k)*(y+m) := by
    rw [hc,dist_eq_norm,point_sub,← real_inner_self_eq_norm_sq,inner_point he hf hef]; ring
  have hnorm (x y : ℝ) (h : (x+k)^2+(y+m)^2+(x+k)*(y+m) = d/4+3*d*t^2) :
      dist (point e f x y) (arcCenter R r e f) = 1 := by nlinarith only [hdist x y,h,ht2,dist_nonneg (x := point e f x y) (y := arcCenter R r e f)]
  refine ⟨?_,?_,k,m,sub_nonneg.mpr hk,sub_nonneg.mpr hm,hc⟩
  · convert hnorm R 0 (by dsimp [k,m,d,chordSq]; ring) using 2; simp [point]
  · convert hnorm 0 r (by dsimp [k,m,d,chordSq]; ring) using 2; simp [point]

private theorem tangent_side {a b n : Plane} (hn : ‖n‖ = 1) (ha : inner ℝ a n = 0)
    (hb : ‖b-a‖^2 ≤ 2*inner ℝ b n) : radialFan a b ⊆ {x | 0 ≤ inner ℝ x n} := by
  apply convexHull_min _ (convex_halfSpace_ge ⟨fun _ _ => inner_add_left ..,fun _ _ => real_inner_smul_left ..⟩ _)
  apply insert_subset (by simp)
  intro x hx
  let z := a+n
  have haz : a ∈ closedBall z 1 := by simp [z,mem_closedBall,dist_eq_norm,hn]
  have hbz : b ∈ closedBall z 1 := by
    have he := norm_sub_square (b-a) n
    rw [inner_sub_left,ha,hn] at he
    change dist b (a+n) ≤ 1
    rw [dist_eq_norm, ← sub_sub]
    nlinarith only [he,hb,sq_nonneg (‖b-a-n‖-1)]
  have h := hx z haz hbz
  have hdist : ‖z-x‖ ≤ 1 := by rw [← dist_eq_norm,dist_comm]; exact h
  have hinner := real_inner_le_norm (z-x) n
  rw [hn,mul_one,inner_sub_left,show z=a+n from rfl,inner_add_left,ha,real_inner_self_eq_norm_sq,hn] at hinner
  change 0 ≤ inner ℝ x n
  linarith

private theorem every_point {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) (x : Plane) :
    ∃ s t, x = point e f s t := by
  have hind : LinearIndependent ℝ ![e,f] := by
    rw [linearIndependent_fin2]
    change f ≠ 0 ∧ ∀ s : ℝ, s • f ≠ e
    refine ⟨fun h => by simp [h] at hf,fun s hs => ?_⟩
    have h₁ : inner ℝ (s • f) f = inner ℝ e f := congrArg (fun z => inner ℝ z f) hs
    have h₂ : inner ℝ (s • f) e = inner ℝ e e := congrArg (fun z => inner ℝ z e) hs
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hf,hef] at h₁
    have hfe : inner ℝ f e = 1/2 := (real_inner_comm ..).trans hef
    rw [real_inner_smul_left,hfe,real_inner_self_eq_norm_sq,he] at h₂
    linarith
  have hsp := hind.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])
  rw [Matrix.range_cons_cons_empty] at hsp
  obtain ⟨s,t,h⟩ := Submodule.mem_span_pair.mp (show x ∈ Submodule.span ℝ {e,f} from hsp ▸ Submodule.mem_top)
  exact ⟨s,t,h.symm⟩

private theorem fan_sign {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2)
    {R r s t : ℝ} (hr : 0 ≤ r) (hd : chordSq R r ≤ r) (hx : point e f s t ∈ radialFan (R • e) (r • f)) : 0 ≤ t := by
  let q := 1/Real.sqrt 3
  let n := point e f (-q) (2*q)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q^2 = 1/3 := by dsimp [q]; norm_num [div_pow, Real.sq_sqrt]
  have hq1 : 1 ≤ 3*q := by nlinarith only [hq,hq2,sq_nonneg (q-1)]
  have hn : ‖n‖ = 1 := by
    have hh := inner_point he hf hef (-q) (2*q) (-q) (2*q)
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith only [hh,hq2,norm_nonneg n]
  have hi (a b : ℝ) : inner ℝ (point e f a b) n = 3*q*b/2 := by
    rw [show n=point e f (-q) (2*q) from rfl,inner_point he hf hef]; ring
  have h0 : inner ℝ (R • e) n = 0 := by simpa [point] using hi R 0
  have hz : inner ℝ (r • f) n = 3*q*r/2 := by simpa [point] using hi 0 r
  have hd2 : ‖r • f - R • e‖^2 = chordSq R r := by
    have h := inner_point he hf hef (-R) r (-R) r
    rw [real_inner_self_eq_norm_sq] at h
    rw [show r • f - R • e = point e f (-R) r by dsimp [point]; module,h]
    dsimp [chordSq]; ring
  have hh := tangent_side hn h0 (show ‖r • f - R • e‖^2 ≤ 2*inner ℝ (r • f) n by
    rw [hd2,hz]; nlinarith only [hd,mul_le_mul_of_nonneg_right hq1 hr]) hx
  change 0 ≤ inner ℝ (point e f s t) n at hh
  rw [hi] at hh
  by_contra! ht
  nlinarith only [hh,mul_neg_of_pos_of_neg hq ht]

private theorem fan_swap (a b : Plane) : radialFan a b = radialFan b a := by
  have hs : spindle a b = spindle b a := Set.ext fun _ => ⟨fun h z hb ha => h z ha hb,fun h z ha hb => h z hb ha⟩
  rw [radialFan,radialFan,hs]

theorem fan_subset_wedge {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {e f : Plane}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) : radialFan ((1-r) • e) (r • f) ⊆ wedge ((1-r) • e) (r • f) := by
  let R := 1-r
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  have hthird : 1/3 ≤ r := by
    have hs : 0 < Real.sqrt 3 := by positivity
    have hs' : 1/Real.sqrt 3 ≤ 2/3 := (div_le_iff₀ hs).mpr (by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ)),Real.sqrt_nonneg 3])
    linarith
  have hd : chordSq R r ≤ r := by dsimp [chordSq,R]; nlinarith only [mul_nonneg (show 0 ≤ 3*r-1 by linarith) hR.le]
  have hd' : chordSq r R ≤ R := by dsimp [chordSq,R] at hd ⊢; linarith
  rintro x hx
  obtain ⟨s,t,hx'⟩ := every_point he hf hef x
  have ht := fan_sign he hf hef hr.le hd (hx' ▸ hx)
  have hs : 0 ≤ s := by
    apply fan_sign hf he ((real_inner_comm ..).trans hef) hR.le hd' (s := t)
    simpa only [fan_swap (r • f) (R • e),point,add_comm (t • f) (s • e)] using (show point e f s t ∈ radialFan (R • e) (r • f) from hx' ▸ hx)
  refine ⟨s/R,t/r,by positivity,by positivity,?_⟩
  rw [smul_smul,smul_smul,div_mul_cancel₀ _ hR.ne',div_mul_cancel₀ _ hr.ne']
  exact hx'

theorem fan_eq_sector {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {e f : Plane}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) :
    let R := 1-r
    let c := arcCenter R r e f
    (0:Plane) ∈ ball c 1 ∧ radialFan (R • e) (r • f) = wedge (R • e) (r • f) ∩ closedBall c 1 := by
  let R := 1-r
  let c := arcCenter R r e f
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  obtain ⟨ha,hb,k,m,hk,hm,hc⟩ := arc_center_geometry hlo hhi he hf hef
  have hfe : inner ℝ f e = 1/2 := (real_inner_comm ..).trans hef
  have hec : inner ℝ e c = -k-m/2 := by
    rw [show c=point e f (-k) (-m) from hc]; simp [point,inner_add_right,real_inner_smul_right,he,hef]; ring
  have hfc : inner ℝ f c = -m-k/2 := by
    rw [show c=point e f (-k) (-m) from hc]; simp [point,inner_add_right,real_inner_smul_right,hf,hfe]; ring
  have hza : inner ℝ (R • e) c ≤ 0 := by rw [real_inner_smul_left,hec]; exact mul_nonpos_of_nonneg_of_nonpos hR.le (by linarith)
  have hzb : inner ℝ (r • f) c ≤ 0 := by rw [real_inner_smul_left,hfc]; exact mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
  have h0 : (0:Plane) ∈ ball c 1 := by
    have hh := norm_sub_square (R • e) c
    rw [← dist_eq_norm,show dist (R • e) c = 1 from ha,norm_smul_of_nonneg hR.le,he,mul_one] at hh
    rw [mem_ball,dist_zero_left]
    nlinarith only [hh,hza,sq_pos_of_pos hR,sq_nonneg (‖c‖-1)]
  refine ⟨h0,Subset.antisymm (subset_inter (fan_subset_wedge hlo hhi he hf hef)
    (fan_subset_disk (ball_subset_closedBall h0) (mem_closedBall.mpr ha.le) (mem_closedBall.mpr hb.le))) ?_⟩
  have hc' : c = -(k/R) • (R • e) + -(m/r) • (r • f) := by
    rw [show c=point e f (-k) (-m) from hc,smul_smul,smul_smul,neg_mul,neg_mul,div_mul_cancel₀ _ hR.ne',div_mul_cancel₀ _ hr.ne']; rfl
  apply wedge_disk_subset_fan (div_nonneg hk hR.le) (div_nonneg hm hr.le) hc' ha hb
  · rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_smul_of_nonneg hR.le,he]; nlinarith only [hza,sq_pos_of_pos hR]
  · rw [inner_sub_right,real_inner_smul_left,real_inner_smul_right,hef]
    nlinarith only [hza,mul_pos hR hr,show inner ℝ (R • e) c = R*inner ℝ e c from real_inner_smul_left ..]
  · rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_smul_of_nonneg hr.le,hf]; nlinarith only [hzb,sq_pos_of_pos hr]
  · rw [inner_sub_right,real_inner_smul_left,real_inner_smul_right,hfe]
    nlinarith only [hzb,mul_pos hR hr,show inner ℝ (r • f) c = r*inner ℝ f c from real_inner_smul_left ..]

abbrev Side := {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2}

noncomputable def sideCenter (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Plane :=
  arcCenter (1-r) r (u s.val.1) (-u s.val.2)

def sideWedge (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Set Plane :=
  wedge ((1-r) • u s.val.1) ((-r) • u s.val.2)

private theorem side_angle {u : Fin 3 → Plane} (hu : IsEquilateralFrame u) (s : Side) :
    inner ℝ (u s.val.1) (-u s.val.2) = 1/2 := by rw [inner_neg_right,frame_inner hu s.property]; ring

theorem side_sector {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) : (0:Plane) ∈ ball (sideCenter r u s) 1 ∧
    radialFan ((1-r) • u s.val.1) ((-r) • u s.val.2) = sideWedge r u s ∩ closedBall (sideCenter r u s) 1 := by
  simpa [sideCenter,sideWedge,neg_smul] using fan_eq_sector hlo hhi (hu.1 s.val.1)
    (show ‖-u s.val.2‖=1 by simp [hu.1]) (side_angle hu s)

private theorem farther_vertex {e f a b c : Plane} {k m t : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hc : c = point e f (-k) (-m)) (hz : ‖a‖=‖b‖) (he : inner ℝ a e ≤ inner ℝ b e)
    (hf : inner ℝ a f ≤ inner ℝ b f) : dist (t • a) c ≤ dist (t • b) c := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,norm_sub_square,norm_smul_of_nonneg ht,hz,real_inner_smul_left]
  have h : inner ℝ b c ≤ inner ℝ a c := by
    simp only [hc,point,inner_add_right,real_inner_smul_right]
    nlinarith only [mul_le_mul_of_nonneg_left he hk,mul_le_mul_of_nonneg_left hf hm]
  linarith only [mul_le_mul_of_nonneg_left h ht]

theorem all_vertices_mem {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) (k : Fin 3) :
    (1-r) • u k ∈ closedBall (sideCenter r u s) 1 ∧ (-r) • u k ∈ closedBall (sideCenter r u s) 1 := by
  let i := s.val.1
  let j := s.val.2
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 ≤ 1-r := by linarith
  have hii (l : Fin 3) : inner ℝ (u l) (u l) = 1 := by rw [real_inner_self_eq_norm_sq,hu.1]; norm_num
  have hmax (i j : Fin 3) : inner ℝ (u i) (u j) ≤ 1 := by simpa [hu.1] using real_inner_le_norm (u i) (u j)
  have hmin (i j : Fin 3) : -(1/2) ≤ inner ℝ (u i) (u j) := by
    by_cases h : i=j
    · rw [h,hii]; norm_num
    · exact (frame_inner hu h).ge
  obtain ⟨ha,hb,a,b,hka,hmb,hc⟩ := arc_center_geometry hlo hhi (hu.1 i) (show ‖-u j‖=1 by simp [hu.1]) (side_angle hu s)
  constructor
  · apply mem_closedBall.mpr
    exact (farther_vertex hka hmb hR hc ((hu.1 k).trans (hu.1 i).symm) (by rw [hii]; exact hmax ..)
      (by rw [side_angle hu s,inner_neg_right]; linarith [hmin k j])).trans ha.le
  · rw [neg_smul,← smul_neg]
    apply mem_closedBall.mpr
    apply (farther_vertex hka hmb hr.le hc (by simp [hu.1] : ‖-u k‖ = ‖-u j‖) ?_ ?_).trans hb.le
    · rw [inner_neg_left,inner_neg_left,frame_inner hu s.property.symm]; linarith [hmin k i]
    · rw [inner_neg_neg,inner_neg_neg,hii]; exact hmax ..

theorem hexagon_eq_disks {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : circularHexagon r u = ⋂ s : Side, closedBall (sideCenter r u s) 1 := by
  apply Subset.antisymm
  · rintro x ⟨i,j,_,hx⟩
    apply mem_iInter.mpr
    intro s
    exact fan_subset_disk (ball_subset_closedBall (side_sector hlo hhi hu s).1)
      (all_vertices_mem hlo hhi hu s i).1 (all_vertices_mem hlo hhi hu s j).2 hx
  · intro x hx
    obtain ⟨i,j,l,n,hij,hl,hn,h⟩ := frame_wedge_cover hu x
    let s : Side := ⟨(i,j),hij⟩
    refine ⟨i,j,hij,?_⟩
    rw [show radialFan ((1-r) • u i) ((-r) • u j) = _ from (side_sector hlo hhi hu s).2]
    refine ⟨?_,mem_iInter.mp hx s⟩
    have hr := minRadius_pos.trans_le hlo
    have hR : 0 < 1-r := by linarith
    refine ⟨l/(1-r),n/r,by positivity,by positivity,?_⟩
    change x = _ • ((1-r) • u i) + _ • ((-r) • u j)
    rw [smul_smul,smul_smul,div_mul_cancel₀ _ hR.ne',mul_neg,div_mul_cancel₀ _ hr.ne',neg_smul]
    simpa [sub_eq_add_neg] using h

theorem convex_hexagon {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : Convex ℝ (circularHexagon r u) := by
  rw [hexagon_eq_disks hlo hhi hu]; exact convex_iInter fun _ => convex_closedBall ..

open Filter

open scoped Topology

noncomputable def sideArc (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Set Plane :=
  sideWedge r u s ∩ sphere (sideCenter r u s) 1

theorem hexagon_interior_eq_balls {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : interior (circularHexagon r u) = ⋂ s : Side, ball (sideCenter r u s) 1 := by
  rw [hexagon_eq_disks hlo hhi hu,interior_iInter_of_finite]; simp only [interior_closedBall']

private theorem wedge_smul {a b x : Plane} (hx : x ∈ wedge a b) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ wedge a b := by
  obtain ⟨l,n,hl,hn,h⟩ := hx
  exact ⟨t*l,t*n,mul_nonneg ht hl,mul_nonneg ht hn,by rw [h,smul_add,smul_smul,smul_smul]⟩

theorem side_open_disk_mem_interior {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) {s : Side} {x : Plane} (hx : x ∈ sideWedge r u s)
    (hd : x ∈ ball (sideCenter r u s) 1) : x ∈ interior (circularHexagon r u) := by
  have h0 : (0:Plane) ∈ interior (circularHexagon r u) := by
    rw [hexagon_interior_eq_balls hlo hhi hu]; exact mem_iInter.mpr fun j => (side_sector hlo hhi hu j).1
  have he : ∀ᶠ t : ℝ in 𝓝[>] 1, t • x ∈ ball (sideCenter r u s) 1 := by
    have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
    exact (hc.continuousAt (x := 1)).continuousWithinAt.tendsto (isOpen_ball.mem_nhds (by simpa using hd))
  obtain ⟨t,hd',ht⟩ := (he.and self_mem_nhdsWithin).exists
  change 1 < t at ht
  have ht0 : 0 < t := by linarith
  have htx : t • x ∈ circularHexagon r u := by
    refine ⟨s.val.1,s.val.2,s.property,?_⟩
    rw [(side_sector hlo hhi hu s).2]
    exact ⟨wedge_smul hx ht0.le,ball_subset_closedBall hd'⟩
  have := (convex_hexagon hlo hhi hu).combo_interior_self_mem_interior h0 htx
    (show 0 < 1-t⁻¹ by simpa using inv_lt_one_of_one_lt₀ ht) (inv_nonneg.mpr ht0.le) (by ring)
  simpa [smul_smul,ht0.ne'] using this

end BlaschkeLebesgue.CircularSectors

end

section

open Set Metric OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

namespace BlaschkeLebesgue.CircleReflection

noncomputable def bisect (a b : Plane) : Plane ≃ᵃⁱ[ℝ] Plane :=
  (((AffineIsometryEquiv.vaddConst (𝕜 := ℝ) a).symm.trans (ℝ ∙ (b-a))ᗮ.reflection.toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.vaddConst (𝕜 := ℝ) b))

theorem bisect_apply (a b x : Plane) : bisect a b x = (ℝ ∙ (b-a))ᗮ.reflection (x-a) + b := rfl

@[simp] theorem bisect_left (a b : Plane) : bisect a b a = b := by simp [bisect_apply]

@[simp] theorem bisect_right (a b : Plane) : bisect a b b = a := by
  rw [bisect_apply,Submodule.reflection_orthogonalComplement_singleton_eq_neg]; abel

theorem bisect_fixed {a b x : Plane} (h : dist x a = dist x b) : bisect a b x = x := by
  have hh := Submodule.reflection_sub (show ‖x-a‖ = ‖x-b‖ by simpa [dist_eq_norm] using h)
  rw [sub_sub_sub_cancel_left] at hh
  rw [bisect_apply,hh,sub_add_cancel]

theorem bisect_involutive (a b : Plane) : Function.Involutive (bisect a b) := by
  let f := (ℝ ∙ (b-a))ᗮ.reflection
  intro x
  rw [bisect_apply,bisect_apply]
  change f (f (x-a) + b - a) + b = x
  rw [add_sub_assoc,map_add,show f (f (x-a)) = x-a from Submodule.reflection_reflection _ _,
    show f (b-a) = -(b-a) from Submodule.reflection_orthogonalComplement_singleton_eq_neg _]
  abel

private theorem spindle_convex (a b : Plane) : Convex ℝ (spindle a b) := by
  intro x hx y hy s t hs ht hst z hz hz'
  exact convex_closedBall z 1 (hx z hz hz') (hy z hz hz') hs ht hst

theorem spindle_on_boundary {a b c x : Plane} (h0 : (0:Plane) ∈ ball c 1) (ha : a ∈ closedBall c 1)
    (hb : b ∈ closedBall c 1) (hx : x ∈ radialFan a b) (hd : x ∈ sphere c 1) : x ∈ spindle a b := by
  have hne : (spindle a b).Nonempty := ⟨a,fun _ h _ => h⟩
  rw [radialFan,convexHull_insert hne,(spindle_convex a b).convexHull_eq,convexJoin_singleton_left] at hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
  obtain ⟨l,n,hl,hn,hs,hx'⟩ := hxy
  rcases hl.eq_or_lt with h | h
  · subst l
    have hn1 : n=1 := by linarith
    have hyx : y=x := by simpa [hn1] using hx'
    exact hyx ▸ hy
  · have hit := (convex_closedBall c 1).combo_interior_self_mem_interior
      (ball_subset_interior_closedBall h0) (hy c ha hb) h hn hs
    rw [hx',interior_closedBall'] at hit
    exact False.elim ((mem_sphere.mp hd).not_lt hit)

private theorem side_distances {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) :
    dist ((1-r) • u s.val.1) (sideCenter r u s) = 1 ∧ dist ((-r) • u s.val.2) (sideCenter r u s) = 1 := by
  have hf : ‖-u s.val.2‖=1 := by simp [hu.1]
  have hij : inner ℝ (u s.val.1) (-u s.val.2) = 1/2 := by rw [inner_neg_right,frame_inner hu s.property]; ring
  obtain ⟨ha,hb,_⟩ := arc_center_geometry hlo hhi (hu.1 s.val.1) hf hij
  exact ⟨ha,by simpa [sideCenter,neg_smul] using hb⟩

theorem sideArc_eq_spindle {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) :
    sideArc r u s = spindle ((1-r) • u s.val.1) ((-r) • u s.val.2) ∩ sphere (sideCenter r u s) 1 := by
  have ⟨ha,hb⟩ := side_distances hlo hhi hu s
  have ⟨h0,hf⟩ := side_sector hlo hhi hu s
  ext x
  constructor
  · rintro ⟨hw,hd⟩
    exact ⟨spindle_on_boundary h0 (mem_closedBall.mpr ha.le) (mem_closedBall.mpr hb.le)
      (hf.symm ▸ ⟨hw,mem_closedBall.mpr (mem_sphere.mp hd).le⟩) hd,hd⟩
  · rintro ⟨hx,hd⟩
    exact ⟨(show x ∈ sideWedge r u s ∩ _ from hf ▸ spindle_subset_fan _ _ hx).1,hd⟩

private theorem bisect_spindle {a b x : Plane} (hx : x ∈ spindle a b) : bisect a b x ∈ spindle a b := by
  let e := bisect a b
  intro z ha hb
  obtain ⟨z,rfl⟩ := e.surjective z
  change dist (e x) (e z) ≤ 1
  rw [e.dist_map]
  apply hx z
  · change dist b (e z) ≤ 1 at hb
    rwa [show b=e a from (bisect_left ..).symm,e.dist_map] at hb
  · change dist a (e z) ≤ 1 at ha
    rwa [show a=e b from (bisect_right ..).symm,e.dist_map] at ha

noncomputable def axisPoint (r : ℝ) (e : Plane) : Plane := ((1-2*r)/(2-3*r)) • e

theorem axisPoint_geometry {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2)
    {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 1/2) :
    let R := 1-r
    axisPoint r e ∈ segment ℝ 0 (R • e) ∧ dist (axisPoint r e) (R • e) = dist (axisPoint r e) (r • f) := by
  let q := (1-2*r)/(2-3*r)
  let R := 1-r
  have hr := minRadius_pos.trans_le hlo
  have hR : 0 < R := by dsimp [R]; linarith
  have hd : 0 < 2-3*r := by linarith
  have hq : 0 ≤ q := div_nonneg (by linarith) hd.le
  have heq : q*(2-3*r) = 1-2*r := div_mul_cancel₀ _ hd.ne'
  have hqR : q ≤ R := by
    dsimp [q]; apply (div_le_iff₀ hd).mpr
    dsimp [R]; nlinarith only [sq_nonneg (r-1/2)]
  constructor
  · refine ⟨1-q/R,q/R,sub_nonneg.mpr ((div_le_one hR).mpr hqR),by positivity,by ring,?_⟩
    change (1-q/R) • (0:Plane) + (q/R) • (R • e) = q • e
    simp only [smul_zero,zero_add,smul_smul,div_mul_cancel₀ _ hR.ne']
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    change dist (q • e) (R • e) ^ 2 = dist (q • e) (r • f)^2
    simp only [dist_eq_norm,norm_sub_square,norm_smul_of_nonneg hR.le,norm_smul_of_nonneg hr.le,
      norm_smul_of_nonneg hq,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hf,hef]
    dsimp [R]; nlinarith only [heq]

theorem side_reflection {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) (s : Side) :
    let a := (1-r) • u s.val.1
    let b := (-r) • u s.val.2
    let Q := axisPoint r (u s.val.1)
    let E := bisect a b
    E a = b ∧ E b = a ∧ E Q = Q ∧ E (sideCenter r u s) = sideCenter r u s ∧
      E '' sideArc r u s = sideArc r u s ∧ E '' segment ℝ Q b = segment ℝ Q a := by
  let a := (1-r) • u s.val.1
  let b := (-r) • u s.val.2
  let Q := axisPoint r (u s.val.1)
  let E := bisect a b
  change E a = b ∧ E b = a ∧ E Q = Q ∧ E (sideCenter r u s) = _ ∧ E '' _ = _ ∧ E '' _ = _
  have hfix : E Q = Q := by
    apply bisect_fixed
    have hij : inner ℝ (u s.val.1) (-u s.val.2) = 1/2 := by rw [inner_neg_right,frame_inner hu s.property]; ring
    simpa [a,b,Q,neg_smul] using (axisPoint_geometry hlo hhi (hu.1 s.val.1) (by simp [hu.1]) hij).2
  obtain ⟨h1,h2⟩ := side_distances hlo hhi hu s
  have hcenter : E (sideCenter r u s) = sideCenter r u s := by apply bisect_fixed; rw [dist_comm _ a,dist_comm _ b]; exact h1.trans h2.symm
  refine ⟨bisect_left ..,bisect_right ..,hfix,hcenter,?_,?_⟩
  · rw [sideArc_eq_spindle hlo hhi hu s]
    have hm {x : Plane} (hx : x ∈ spindle a b ∩ sphere (sideCenter r u s) 1) : E x ∈ spindle a b ∩ sphere (sideCenter r u s) 1 := by
      refine ⟨bisect_spindle hx.1,?_⟩
      rw [mem_sphere,← hcenter,E.dist_map]; exact hx.2
    ext x
    exact ⟨fun ⟨y,hy,hyx⟩ => hyx ▸ hm hy,fun hx => ⟨E x,hm hx,bisect_involutive a b x⟩⟩
  · calc
      E '' segment ℝ Q b = segment ℝ (E Q) (E b) := image_segment ℝ E.toAffineEquiv.toAffineMap _ _
      _ = _ := by rw [hfix,show E b = a from bisect_right ..]

end BlaschkeLebesgue.CircleReflection

end

section

open Set Metric Filter OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection

open scoped Topology ContDiff

namespace BlaschkeLebesgue.CircleRadii

theorem wedge_scale {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (e f : Plane) : wedge (R • e) (r • f) = wedge e f := by
  ext x
  constructor
  · rintro ⟨s,t,hs,ht,h⟩; exact ⟨s*R,t*r,mul_nonneg hs hR.le,mul_nonneg ht hr.le,by simpa only [smul_smul] using h⟩
  · rintro ⟨s,t,hs,ht,h⟩; exact ⟨s/R,t/r,by positivity,by positivity,by simpa only [smul_smul,div_mul_cancel₀ _ hR.ne',div_mul_cancel₀ _ hr.ne'] using h⟩

def sideCone (u : Fin 3 → Plane) (s : Side) : Set Plane := wedge (u s.val.1) (-u s.val.2)

theorem wedge_eq_sideCone {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (u : Fin 3 → Plane) (s : Side) :
    sideWedge r u s = sideCone u s := by
  change wedge ((1-r) • _) ((-r) • _) = wedge _ _
  rw [neg_smul,← smul_neg,wedge_scale (sub_pos.mpr hr1) hr]

end BlaschkeLebesgue.CircleRadii

end

section

open Set Metric Function

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.CircleRadii

namespace BlaschkeLebesgue.ComparisonCells

def chordCone (q a b : Plane) : Set Plane := {x | x-q ∈ wedge (a-q) (b-q)}

def innerCone (q a b : Plane) : Set Plane :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ x-q = s • (a-q) + t • (b-q)}

theorem half_subset_cone (q a b : Plane) : innerCone q a b ⊆ chordCone q a b :=
  fun _ ⟨s,t,hs,ht,h⟩ => ⟨s,t,hs,hs.trans ht,h⟩

private theorem tangent_strict {b c x : Plane} (hb : dist b c=1) (hx : x∈ball c 1) :
    ⟪b-c,x-b⟫ < 0 := by
  have hn : ‖b-c‖=1 := by rwa [←dist_eq_norm]
  have hn' : ‖x-c‖<1 := by simpa [mem_ball,dist_eq_norm] using hx
  have h := real_inner_le_norm (b-c) (x-c)
  rw [show x-b=(x-c)-(b-c) by abel,inner_sub_right,real_inner_self_eq_norm_sq,hn]
  rw [hn,one_mul] at h
  linarith

theorem chordCone_wedge {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) :
    let a := (1-r) • u i.val.1
    let b := (-r) • u i.val.2
    let q := axisPoint r (u i.val.1)
    chordCone q a b ∩ ball (sideCenter r u i) 1 ⊆ sideWedge r u i := by
  let e := u i.val.1
  let f := -u i.val.2
  let R := 1-r
  let ξ := (1-2*r)/(2-3*r)
  let q := ξ • e
  let a := R • e
  let b := r • f
  let c := arcCenter R r e f
  have hbform : (-r) • u i.val.2 = b := by simp [b,f]
  change chordCone q a ((-r) • u i.val.2) ∩ ball c 1 ⊆ _
  rw [hbform]
  have hr := minRadius_pos.trans_le hlo
  have hR : 0<R := by dsimp [R]; linarith
  have hden : 0<2-3*r := by linarith
  have hξ : 0≤ξ := div_nonneg (by linarith) hden.le
  have hξR : ξ≤R := by dsimp [ξ]; rw [div_le_iff₀ hden]; dsimp [R]; nlinarith [sq_nonneg (r-1/2)]
  have hef : ⟪e,f⟫ = 1/2 := by dsimp [e,f]; rw [inner_neg_right,frame_inner hu i.property]; ring
  have he : ‖e‖=1 := hu.1 _
  have hf : ‖f‖=1 := by simp [f,hu.1]
  obtain ⟨ha,hb,k,m,hk,hm,hc⟩ := arc_center_geometry hlo hhi he hf hef
  change dist a c = 1 at ha
  change dist b c = 1 at hb
  have hqseg : q ∈ segment ℝ 0 a := (axisPoint_geometry hlo hhi he hf hef).1
  have hq : q∈closedBall c 1 := (convex_closedBall c 1).segment_subset
    (ball_subset_closedBall (side_sector hlo hhi hu i).1) (mem_closedBall.mpr ha.le) hqseg
  have hA : 0≤⟪b-c,a-q⟫ := by
    have hA' : a-q=(R-ξ) • e := (sub_smul R ξ e).symm
    have hfe : ⟪f,e⟫=1/2 := (real_inner_comm e f).trans hef
    rw [hA',real_inner_smul_right]
    apply mul_nonneg (sub_nonneg.mpr hξR)
    change 0 ≤ ⟪r • f-arcCenter R r e f,e⟫
    rw [hc]
    simp only [point,inner_sub_left,inner_add_left,real_inner_smul_left,hfe,real_inner_self_eq_norm_sq,he]
    linarith
  have hB : 0≤⟪b-c,b-q⟫ := by
    have hb' : ‖b-c‖=1 := by rwa [←dist_eq_norm]
    have hq' : ‖q-c‖≤1 := by simpa [mem_closedBall,dist_eq_norm] using hq
    have h := real_inner_le_norm (b-c) (q-c)
    rw [hb',one_mul] at h
    rw [show b-q=(b-c)-(q-c) by abel,inner_sub_right,real_inner_self_eq_norm_sq,hb']
    linarith
  rintro x ⟨⟨s,t,hs,ht,hx⟩,hd⟩
  have ht1 : t<1 := by
    by_contra! h
    have hx' : x-b=s • (a-q)+(t-1) • (b-q) := by
      rw [sub_smul,one_smul,←add_sub_assoc,←hx]; abel
    have hn := tangent_strict hb hd
    rw [hx',inner_add_right,real_inner_smul_right,real_inner_smul_right] at hn
    linarith only [hn,mul_nonneg hs hA,mul_nonneg (sub_nonneg.mpr h) hB]
  rw [wedge_eq_sideCone hr (by linarith)]
  refine ⟨(1-t)*ξ+s*(R-ξ),t*r,add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) hξ)
      (mul_nonneg hs (sub_nonneg.mpr hξR)),mul_nonneg ht hr.le,?_⟩
  have hGet := sub_eq_iff_eq_add.mp hx
  rw [hGet]
  change s • (R • e-ξ • e)+t • (r • f-ξ • e)+ξ • e = _ • e + _ • f
  module

theorem chordCone_inside {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) :
    let a := (1-r) • u i.val.1
    let b := (-r) • u i.val.2
    let q := axisPoint r (u i.val.1)
    chordCone q a b ∩ ball (sideCenter r u i) 1 ⊆ interior (circularHexagon r u) :=
  fun _ hx => side_open_disk_mem_interior hlo hhi hu (chordCone_wedge hlo hhi hu i hx) hx.2

end BlaschkeLebesgue.ComparisonCells

end

section

open Set Metric Function

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection

namespace BlaschkeLebesgue.ComparisonCells

noncomputable def axes (q a b : Plane) (h : LinearIndependent ℝ ![a-q,b-q]) :
    Module.Basis (Fin 2) ℝ Plane :=
  Module.Basis.mk h ((h.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])).ge)

noncomputable def coeff {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q])
    (i : Fin 2) : Plane →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((axes q a b h).coord i)

theorem coord_expansion {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q]) (x : Plane) :
    x-q=coeff h 0 (x-q) • (a-q)+coeff h 1 (x-q) • (b-q) := by
  have hs := (axes q a b h).sum_repr (x-q)
  simpa [Fin.sum_univ_two,axes,coeff,Module.Basis.coord_apply] using hs.symm

theorem coord_vector {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q]) :
    coeff h 0 (a-q)=1 ∧ coeff h 0 (b-q)=0 ∧ coeff h 1 (a-q)=0 ∧ coeff h 1 (b-q)=1 := by
  have hc (i j : Fin 2) : coeff h i (![a-q,b-q] j)=if j=i then 1 else 0 :=
    Module.Basis.mk_coord_apply (i := i) (j := j)
  exact ⟨by simpa using hc 0 0,by simpa using hc 0 1,by simpa using hc 1 0,by simpa using hc 1 1⟩

theorem mem_inner_iff {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q]) {x : Plane} :
    x∈innerCone q a b ↔ 0 ≤ coeff h 0 (x-q) ∧ coeff h 0 (x-q) ≤ coeff h 1 (x-q) := by
  obtain ⟨h0,h1,h2,h3⟩ := coord_vector h
  constructor
  · rintro ⟨s,t,hs,ht,hx⟩
    simpa only [hx,map_add,map_smul,h0,h1,h2,h3,smul_eq_mul,mul_zero,zero_add,mul_one,add_zero] using And.intro hs ht
  · rintro ⟨hs,ht⟩
    exact ⟨_,_,hs,ht,coord_expansion h x⟩

theorem coeff_reflection {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q]) (hq : bisect a b q=q) (x : Plane) :
    coeff h 0 (bisect a b x-q)=coeff h 1 (x-q) ∧ coeff h 1 (bisect a b x-q)=coeff h 0 (x-q) := by
  let E := bisect a b
  have hq' : E q=q := hq
  have hd (y : Plane) : E.linearIsometryEquiv (y-q)=E y-q := by simpa only [vsub_eq_sub,hq'] using E.map_vsub y q
  have he : bisect a b x-q=coeff h 0 (x-q) • (b-q)+coeff h 1 (x-q) • (a-q) := by
    calc E x-q = E.linearIsometryEquiv (x-q) := (hd x).symm
         _ = _ := by conv_lhs => rw [coord_expansion h x,map_add,map_smul,map_smul,hd,hd]; simp only [E,bisect_left,bisect_right]
  obtain ⟨h0,h1,h2,h3⟩ := coord_vector h
  simp only [he,map_add,map_smul,h0,h1,h2,h3,smul_eq_mul,mul_zero,zero_add,mul_one,add_zero,and_self]

theorem coeff_equal_fixed {q a b : Plane} (h : LinearIndependent ℝ ![a-q,b-q]) (hq : bisect a b q=q)
    {x : Plane} (hx : coeff h 0 (x-q)=coeff h 1 (x-q)) : bisect a b x=x := by
  have hcoeff := coeff_reflection h hq x
  apply sub_left_injective (b := q)
  change bisect a b x-q=x-q
  rw [coord_expansion h (bisect a b x),hcoeff.1,hcoeff.2,hx]
  simpa only [hx] using (coord_expansion h x).symm

theorem independent_axes {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) :
    let a := (1-r) • u i.val.1
    let b := (-r) • u i.val.2
    let q := axisPoint r (u i.val.1)
    LinearIndependent ℝ ![a-q,b-q] := by
  let e := u i.val.1
  let f := -u i.val.2
  let ξ := (1-2*r)/(2-3*r)
  let q := ξ • e
  let A := (1-r) • e-q
  let B := r • f-q
  have hbform : (-r) • u i.val.2 = r • f := by simp [f]
  change LinearIndependent ℝ ![A,(-r) • u i.val.2 - q]
  rw [hbform,linearIndependent_fin2]
  change B≠0 ∧ ∀ k : ℝ, k • B ≠ A
  have hr := minRadius_pos.trans_le hlo
  have hden : 0<2-3*r := by linarith
  have hξ : ξ<1-r := by
    dsimp [ξ]; rw [div_lt_iff₀ hden]; nlinarith [sq_nonneg (r-1/2)]
  have hef : ⟪e,f⟫ = 1/2 := by dsimp [e,f]; rw [inner_neg_right,frame_inner hu i.property]; ring
  have hfe : ⟪f,e⟫ = 1/2 := (real_inner_comm e f).trans hef
  have he : ‖e‖=1 := hu.1 _
  have hf : ‖f‖=1 := by simp [f,hu.1]
  let d := fun x : Plane => 2*⟪f,x⟫-⟪e,x⟫
  have hA : d A=0 := by simp only [d,A,q,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hfe]; ring
  have hB : d B=3*r/2 := by simp only [d,B,q,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hf,hfe,hef]; ring
  have ha : A≠0 := by
    have h : A=(1-r-ξ) • e := (sub_smul _ _ _).symm
    rw [h]; exact smul_ne_zero (sub_ne_zero.mpr hξ.ne') (by intro he0; simp [he0] at he)
  refine ⟨fun hh => ?_,fun k hh => ?_⟩
  · rw [hh] at hB
    dsimp [d] at hB
    simp only [inner_zero_right,mul_zero,sub_zero] at hB
    linarith
  · have h : k*(3*r/2)=0 := by
      calc _ = k*d B := by rw [hB]
           _ = d (k • B) := by dsimp [d]; simp only [real_inner_smul_right]; ring
           _ = 0 := hh ▸ hA
    have hk := (mul_eq_zero.mp h).resolve_right (by positivity)
    simp only [hk,zero_smul] at hh
    exact ha hh.symm

end BlaschkeLebesgue.ComparisonCells

end

section

open Set Metric Filter Function MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal ContDiff

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.ShapeVariation

noncomputable def Deformation.identity : Deformation where
  map := Homeomorph.refl Plane
  inverseLip := ⟨1, LipschitzWith.id⟩
  regular := univ
  isOpen_regular := isOpen_univ
  regular_ae := by simp
  image_regular_ae := by simp
  smoothOn := contDiff_id.contDiffOn
  inverseSmoothOn := contDiff_id.contDiffOn

theorem sobolev_variational_inequality {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) :
    firstEigenvalue K p*(∫ x, |u x|^p) ≤ ∫ x, ‖G x‖^p := by
  have hm : 0 ≤ ∫ x, |u x|^p := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  obtain h0 | hpos := hm.eq_or_lt
  · rw [← h0,mul_zero]; exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  · have hJ (x) : Deformation.identity.jac x = 1 := by
      simp [Deformation.identity,Deformation.jac,ContinuousLinearMap.det]
    have h := Deformation.identity.eigenvalue_le_sobolev_transport hK hp (M := 1) (L := 1)
      zero_le_one zero_le_one (by simp [hJ]) (by simp [Deformation.identity]) hz
      (by simpa only [hJ,one_mul] using hpos)
    apply (le_div_iff₀ hpos).mp
    simp only [hJ,one_mul] at h
    simpa [Deformation.identity] using h

private theorem lp_approx_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : ℕ → Plane → V) (a b : Plane → V) (t : ℝ)
    (hu : ∀ n, MemLp (u n) q volume) (ha : MemLp a q volume)
    (h1 : Tendsto (fun n => lpNorm (u n-a) q volume) atTop (𝓝 0))
    (h2 : Tendsto (fun n => lpNorm (v n-b) q volume) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm ((u n+t • v n)-(a+t • b)) q volume) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => lpNorm_nonneg)
    (g := fun n => lpNorm (u n-a) q volume+‖t‖*lpNorm (v n-b) q volume)
  · intro n
    rw [show (u n+t • v n)-(a+t • b) = (u n-a)+t • (v n-b) by rw [smul_sub]; abel]
    simpa only [lpNorm_const_smul, coe_nnnorm] using
      lpNorm_add_le ((hu n).sub ha) (g := t • (v n-b)) hq
  · simpa using h1.add (h2.const_mul ‖t‖)

theorem ZeroTraceTrial.add_smul {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    (hv : ZeroTraceTrial K p v H) (t : ℝ) : ZeroTraceTrial K p (u+t • v) (G+t • H) := by
  obtain ⟨hu,hG,f,hf,hfu,hfG⟩ := hu
  obtain ⟨hv,hH,g,hg,hgv,hgH⟩ := hv
  have hc (n) : HasCompactSupport (f n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.trans interior_subset)
  have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hgrad (n) : fderiv ℝ (f n+t • g n) = fderiv ℝ (f n)+t • fderiv ℝ (g n) := by
    funext x
    have hf' := ((hf n).1.differentiable (by simp)).differentiableAt (x := x)
    have hg' := ((hg n).1.differentiable (by simp)).differentiableAt (x := x)
    exact ((hf'.hasFDerivAt).add (hg'.hasFDerivAt.const_smul t)).fderiv
  unfold ZeroTraceTrial
  refine And.intro ?_ (And.intro ?_ ?_)
  · exact hu.add (hv.const_smul t)
  · exact MemLp.add (f := G) (g := t • H) hG (MemLp.const_smul (f := H) hH t)
  refine Exists.intro (fun (n : ℕ) => f n+t • g n) ?_
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro n
    refine ⟨(hf n).1.add ((hg n).1.const_smul t),?_⟩
    apply (tsupport_add (f n) (t • g n)).trans
    exact union_subset (hf n).2 ((tsupport_smul_subset_right (fun _ : Plane => t) (g n)).trans (hg n).2)
  · exact lp_approx_add_smul hq f g u v t (fun n => (hf n).1.continuous.memLp_of_hasCompactSupport
      (hc n)) hu hfu hgv
  · simp only [hgrad]
    exact lp_approx_add_smul hq (fun n => fderiv ℝ (f n)) (fun n => fderiv ℝ (g n)) G H t (fun n => ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      ((hc n).fderiv ℝ)) hG hfG hgH

theorem lp_energy_variation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {p : ℝ} (hp : 1 < p)
    (f g : Plane → V) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) (hfm : Measurable f) (hgm : Measurable g) :
    HasDerivAt (fun t : ℝ => ∫ x, ‖f x+t • g x‖^p)
      (p * ∫ x, ‖f x‖^(p-2)*⟪f x,g x⟫) 0 := by
  let W (x : Plane) := ‖f x‖+‖g x‖
  have h0 := zero_lt_one.trans hp
  have hInt : Integrable (fun x => W x^p) := by
    have hi := (hf.norm.add hg.norm).integrable_norm_rpow (by simp [h0]) (by simp)
    simpa only [W, ENNReal.toReal_ofReal h0.le, Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hi
  have h := material_energy_derivative hp zero_le_one (fun _ _ => (1:ℝ)) (fun _ _ => 0)
    (fun t x => f x+t • g x) (fun _ x => g x) W (Eventually.of_forall fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    hInt (fun _ => measurable_const) (fun t => hfm.add (hgm.const_smul t)) measurable_const hgm ?_
  · rw [← integral_const_mul]
    simpa only [zero_mul,one_mul,zero_smul,add_zero,zero_add,mul_assoc] using h
  · filter_upwards with x
    intro t ht
    have ht' : |t| ≤ 1 := by
      exact le_of_lt (by simpa only [mem_ball,Real.dist_eq,sub_zero] using ht)
    refine ⟨hasDerivAt_const _ _,?_,by norm_num,by norm_num,?_,?_⟩
    · simpa using ((hasDerivAt_id t).smul_const (g x)).const_add (f x)
    · rw [one_mul]
      apply (norm_add_le _ _).trans
      apply add_le_add le_rfl
      simpa [norm_smul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right ht' (norm_nonneg (g x))
    · dsimp [W]; linarith [norm_nonneg (f x)]

theorem ground_state_weak_equation {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p)
    {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    (hv : ZeroTraceTrial K p v H) (hum : Measurable u) (hvm : Measurable v)
    (hGm : Measurable G) (hHm : Measurable H)
    (hground : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p)) :
    (∫ x, ‖G x‖^(p-2)*⟪(InnerProductSpace.toDual ℝ Plane).symm (G x),
      (InnerProductSpace.toDual ℝ Plane).symm (H x)⟫) =
      firstEigenvalue K p*(∫ x, |u x|^(p-2)*(u x*v x)) := by
  let ref := (InnerProductSpace.toDual ℝ Plane).symm
  let g (x : Plane) := ref (G x)
  let h (x : Plane) := ref (H x)
  have hgn (x) : ‖g x‖=‖G x‖ := ref.norm_map _
  have hhn (x) : ‖h x‖=‖H x‖ := ref.norm_map _
  have hgm : Measurable g := ref.continuous.measurable.comp hGm
  have hhm : Measurable h := ref.continuous.measurable.comp hHm
  have hg : MemLp g (ENNReal.ofReal p) volume :=
    hu.2.1.norm.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun x => (hgn x).le)
  have hh : MemLp h (ENNReal.ofReal p) volume :=
    hv.2.1.norm.mono' hhm.aestronglyMeasurable (Eventually.of_forall fun x => (hhn x).le)
  let F (t : ℝ) := (∫ x, ‖g x+t • h x‖^p)-firstEigenvalue K p*(∫ x, ‖u x+t • v x‖^p)
  have hd := (lp_energy_variation hp g h hg hh hgm hhm).fun_sub
    ((lp_energy_variation hp u v hu.1 hv.1 hum hvm).const_mul (firstEigenvalue K p))
  have hB (x) (t : ℝ) : ‖g x+t • h x‖=‖(G+t • H) x‖ := by
    change ‖ref (G x)+t • ref (H x)‖=‖G x+t • H x‖
    rw [← ref.map_smul,← map_add,ref.norm_map]
  have hz : F 0=0 := by simp [F,hgn,Real.norm_eq_abs,hground]
  have hmin : IsLocalMin F 0 := by
    apply Eventually.of_forall
    intro t
    change F 0 ≤ F t
    rw [hz]
    apply sub_nonneg.mpr
    simpa only [hB,Pi.add_apply,Pi.smul_apply,Real.norm_eq_abs] using
      sobolev_variational_inequality hK hp.le (hu.add_smul hK hp.le hv t)
  have he := hmin.hasDerivAt_eq_zero hd
  simp only [hgn,Real.norm_eq_abs, RCLike.inner_apply, conj_trivial, mul_comm (v _) (u _)] at he
  change (∫ x, ‖G x‖^(p-2)*⟪g x,h x⟫) = _
  apply (mul_left_cancel₀ (ne_of_gt (zero_lt_one.trans hp)) : p*_ = p*_ → _)
  convert sub_eq_zero.mp he using 1
  ring

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter MeasureTheory Topology

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.MixedBoundaryTests

noncomputable def flux (p : ℝ) (G H : Plane →L[ℝ] ℝ) : ℝ :=
  ‖G‖^(p-2)*⟪(InnerProductSpace.toDual ℝ Plane).symm G,(InnerProductSpace.toDual ℝ Plane).symm H⟫

noncomputable def mass (p u v : ℝ) : ℝ := |u|^(p-2)*(u*v)

theorem flux_add_smul (p a b : ℝ) (G H N : Plane →L[ℝ] ℝ) :
    flux p G (a • H+b • N) = a*flux p G H+b*flux p G N := by
  simp [flux,inner_add_right]
  ring

private theorem cutoff_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {χ φ : X → ℝ} (hm : Measurable χ) (hb : ∀ᵐ x ∂μ, 0 ≤ χ x ∧ χ x ≤ 1)
    (hφ : Integrable φ μ) : Integrable (fun x => χ x*φ x) μ := by
  apply hφ.mono (hm.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg hx.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hx.2

private theorem cutoff_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X} (χ : ℕ → X → ℝ)
    (hm : ∀ n, Measurable (χ n)) (hb : ∀ n, ∀ᵐ x ∂μ, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1)) (φ : X → ℝ) (hφ : Integrable φ μ) :
    Tendsto (fun n => ∫ x, χ n x*φ x ∂μ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖)
    (fun n => (hm n).aestronglyMeasurable.mul hφ.aestronglyMeasurable) hφ.norm
  · intro n
    filter_upwards [hb n] with x hx
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  · filter_upwards [hlim] with x hx
    simpa using hx.mul_const (φ x)

theorem supersolution_of_signed_layer {K F : Set Plane} (hK : IsCompact K) (hF : MeasurableSet F)
    {p : ℝ} (hp : 1 < p) {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ}
    (hu : ZeroTraceTrial K p u G) (hum : Measurable u) (hGm : Measurable G)
    (hground : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hvm : Measurable v) (hHm : Measurable H)
    (χ : ℕ → Plane → ℝ) (N : ℕ → Plane → Plane →L[ℝ] ℝ)
    (hχm : ∀ n, Measurable (χ n)) (hNm : ∀ n, Measurable (N n))
    (hχ : ∀ n, ∀ᵐ x ∂volume.restrict F, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hlim : ∀ᵐ x ∂volume.restrict F, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (htest : ∀ n, ZeroTraceTrial K p (F.indicator (fun x => χ n x*v x))
      (F.indicator (fun x => χ n x • H x+v x • N n x)))
    (hInt : IntegrableOn (fun x => flux p (G x) (H x)) F)
    (hmInt : IntegrableOn (fun x => mass p (u x) (v x)) F)
    (hErr : ∀ n, IntegrableOn (fun x => v x*flux p (G x) (N n x)) F)
    (hSign : ∀ n, ∀ᵐ x ∂volume.restrict F, 0 ≤ v x ∧ flux p (G x) (N n x) ≤ 0) :
    firstEigenvalue K p*(∫ x in F, mass p (u x) (v x)) ≤ ∫ x in F, flux p (G x) (H x) := by
  have hvol := cutoff_tendsto χ hχm hχ hlim _ hInt
  have hmass := (cutoff_tendsto χ hχm hχ hlim _ hmInt).const_mul (firstEigenvalue K p)
  apply le_of_tendsto_of_tendsto hmass hvol (Eventually.of_forall fun n => ?_)
  have h := ground_state_weak_equation hK hp hu (htest n) hum (((hχm n).mul hvm).indicator hF) hGm
    ((((hχm n).smul hHm).add (hvm.smul (hNm n))).indicator hF) hground
  change (∫ x, flux p (G x) (F.indicator (fun x => χ n x • H x+v x • N n x) x)) =
    firstEigenvalue K p*∫ x, mass p (u x) (F.indicator (fun x => χ n x*v x) x) at h
  have hflux (x : Plane) : flux p (G x) (F.indicator (fun y => χ n y • H y+v y • N n y) x) =
      F.indicator (fun y => χ n y*flux p (G y) (H y)+v y*flux p (G y) (N n y)) x := by
    by_cases hx : x ∈ F
    · simp only [indicator_of_mem hx,flux_add_smul]
    · simp [indicator_of_notMem hx,flux]
  have hm (x : Plane) : mass p (u x) (F.indicator (fun y => χ n y*v y) x) =
      F.indicator (fun y => χ n y*mass p (u y) (v y)) x := by
    by_cases hx : x ∈ F
    · simp only [indicator_of_mem hx,mass]; ring
    · simp [indicator_of_notMem hx,mass]
  simp only [hflux, hm, integral_indicator hF,integral_add (cutoff_integrable (hχm n) (hχ n) hInt) (hErr n)] at h
  have he : (∫ x in F, v x*flux p (G x) (N n x)) ≤ 0 :=
    integral_nonpos_of_ae ((hSign n).mono fun x hx => mul_nonpos_of_nonneg_of_nonpos hx.1 hx.2)
  linarith

theorem rigid_flux (p : ℝ) (G H : Plane →L[ℝ] ℝ) (L : Plane ≃ₗᵢ[ℝ] Plane) :
    flux p (G.comp L.toContinuousLinearEquiv.toContinuousLinearMap)
      (H.comp L.toContinuousLinearEquiv.toContinuousLinearMap) = flux p G H := by
  let S := (InnerProductSpace.toDual ℝ Plane).symm
  let A := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hn (v : Plane →L[ℝ] ℝ) : ‖v.comp A‖=‖v‖ :=
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv v L
  have hsum : ‖S (G.comp A)+S (H.comp A)‖ = ‖S G+S H‖ := by
    rw [←map_add, ←map_add, S.norm_map, S.norm_map]
    exact hn (G+H)
  have h1 := norm_add_sq_real (S (G.comp A)) (S (H.comp A))
  have h2 := norm_add_sq_real (S G) (S H)
  rw [hsum,S.norm_map,S.norm_map,hn,hn] at h1
  rw [S.norm_map,S.norm_map] at h2
  change ‖G.comp A‖^(p-2)*⟪S (G.comp A),S (H.comp A)⟫ = ‖G‖^(p-2)*⟪S G,S H⟫
  rw [hn]
  congr 1
  linarith

theorem doubled_integral (e : Plane ≃ᵃⁱ[ℝ] Plane) {F : Set Plane} (hF : MeasurableSet F)
    (hd : Disjoint F (e '' F)) (Q : Plane → ℝ) (hQ : Integrable Q)
    (hout : ∀ᵐ x, x ∉ F ∪ e '' F → Q x=0)
    (heven : ∀ᵐ x ∂volume.restrict F, Q (e x)=Q x) :
    (∫ x, Q x) = 2*(∫ x in F, Q x) := by
  have hF' : MeasurableSet (e '' F) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hF
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hout, setIntegral_union hd hF' hQ.integrableOn hQ.integrableOn,
    (BlaschkeLebesgue.Caps.rigid_measurePreserving e).setIntegral_image_emb e.toHomeomorph.measurableEmbedding,
    integral_congr_ae heven, two_mul]

theorem weak_identity_of_even_extension {K F : Set Plane} (hK : IsCompact K)
    (e : Plane ≃ᵃⁱ[ℝ] Plane) (hF : MeasurableSet F) (hd : Disjoint F (e '' F)) {p : ℝ} (hp : 1 < p)
    {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    (hv : ZeroTraceTrial K p v H) (hum : Measurable u) (hvm : Measurable v)
    (hGm : Measurable G) (hHm : Measurable H)
    (hground : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hi : Integrable (fun x => flux p (G x) (H x))) (hmi : Integrable (fun x => mass p (u x) (v x)))
    (hout : ∀ᵐ x, x ∉ F ∪ e '' F → v x=0 ∧ H x=0)
    (hpair : ∀ᵐ x ∂volume.restrict F,
      u (e x)=u x ∧ v (e x)=v x ∧
      (G (e x)).comp e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap = G x ∧
      (H (e x)).comp e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap = H x) :
    (∫ x in F, flux p (G x) (H x))=firstEigenvalue K p*(∫ x in F, mass p (u x) (v x)) := by
  have h := ground_state_weak_equation hK hp hu hv hum hvm hGm hHm hground
  change (∫ x, flux p (G x) (H x))=firstEigenvalue K p*∫ x, mass p (u x) (v x) at h
  have h1 := doubled_integral e hF hd _ hi
    (hout.mono fun x hx ho => by simp [(hx ho).2,flux]) (hpair.mono fun x hx => ?_)
  · have h2 := doubled_integral e hF hd _ hmi
      (hout.mono fun x hx ho => by simp [(hx ho).1,mass]) (hpair.mono fun x hx => ?_)
    · rw [h1,h2] at h
      linarith
    · simp only [hx.1,hx.2.1]
  · rw [←hx.2.2.1,←hx.2.2.2,rigid_flux]

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.Polarization

noncomputable def sort (e : Plane ≃ᵃⁱ[ℝ] Plane) (F : Set Plane) (f : Plane → ℝ) (x : Plane) : ℝ := by
  classical
  exact if x ∈ F then max (f x) (f (e x)) else min (f x) (f (e x))

theorem split_reflection (e : Plane ≃ᵃⁱ[ℝ] Plane) {F : Set Plane} (hF : MeasurableSet F)
    (hd : Disjoint F (e '' F)) (hcover : ∀ᵐ x, x ∈ F ∪ e '' F)
    (g : Plane → ℝ) (hg : Integrable g) :
    (∫ x, g x) = ∫ x in F, g x+g (e x) := by
  have hm := rigid_measurePreserving e
  have hI : Integrable (fun x => g (e x)) :=
    (hm.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hg
  have hF' : MeasurableSet (e '' F) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hF
  rw [←setIntegral_eq_integral_of_ae_compl_eq_zero (hcover.mono fun x hx h => False.elim (h hx)),
    setIntegral_union hd hF' hg.integrableOn hg.integrableOn,
    hm.setIntegral_image_emb e.toHomeomorph.measurableEmbedding, integral_add hg.integrableOn hI.integrableOn]

private theorem paired {a b U V : ℝ} :
    U*max a b+V*min a b-(U*a+V*b) = (U-V)*max (b-a) 0 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,min_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_left h,min_eq_right h,max_eq_right (sub_nonpos.mpr h)]; ring

theorem weighted_moment_gain (e : Plane ≃ᵃⁱ[ℝ] Plane) (hinvol : Involutive e)
    {F : Set Plane} (hF : MeasurableSet F) (hd : Disjoint F (e '' F))
    (hcover : ∀ᵐ x, x ∈ F ∪ e '' F) (W f : Plane → ℝ)
    (hI : Integrable (fun x => W x*f x)) (hJ : Integrable (fun x => W x*sort e F f x)) :
    (∫ x, W x*sort e F f x)-(∫ x, W x*f x) =
      ∫ x in F, (W x-W (e x))*max (f (e x)-f x) 0 := by
  have hI' := ((rigid_measurePreserving e).integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hI
  have hJ' := ((rigid_measurePreserving e).integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hJ
  have hi : IntegrableOn (fun x => W x*f x+W (e x)*f (e x)) F := (hI.add hI').integrableOn
  have hj : IntegrableOn (fun x => W x*sort e F f x+W (e x)*sort e F f (e x)) F := (hJ.add hJ').integrableOn
  rw [split_reflection e hF hd hcover _ hJ,split_reflection e hF hd hcover _ hI,
    ← integral_sub hj hi]
  apply setIntegral_congr_fun hF
  intro x hx
  have hex : e x ∉ F := fun hf => disjoint_left.mp hd hf (mem_image_of_mem _ hx)
  simp only [sort,if_pos hx,if_neg hex,hinvol x]
  rw [min_comm (f (e x)) (f x)]
  exact paired

theorem near_side_dominates (e : Plane ≃ᵃⁱ[ℝ] Plane) (hinvol : Involutive e)
    {F : Set Plane} (hF : MeasurableSet F) (hd : Disjoint F (e '' F))
    (hcover : ∀ᵐ x, x ∈ F ∪ e '' F) (W f : Plane → ℝ)
    (hstrict : ∀ᵐ x ∂volume.restrict F, W (e x)<W x)
    (hI : Integrable (fun x => W x*f x)) (hJ : Integrable (fun x => W x*sort e F f x))
    (hgain : IntegrableOn (fun x => (W x-W (e x))*max (f (e x)-f x) 0) F)
    (hmax : (∫ x, W x*sort e F f x) ≤ ∫ x, W x*f x) :
    ∀ᵐ x ∂volume.restrict F, f (e x) ≤ f x := by
  have h := weighted_moment_gain e hinvol hF hd hcover W f hI hJ
  have hnon : 0 ≤ᵐ[volume.restrict F] (fun x => (W x-W (e x))*max (f (e x)-f x) 0) :=
    hstrict.mono fun x hx => mul_nonneg (sub_nonneg.mpr hx.le) (le_max_right _ _)
  have he := (integral_eq_zero_iff_of_nonneg_ae hnon hgain).mp
    (le_antisymm (by linarith) (integral_nonneg_of_ae hnon))
  filter_upwards [hstrict,he] with x hx heq
  change (W x-W (e x))*max (f (e x)-f x) 0 = 0 at heq
  have hm := (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hx.ne')
  exact sub_nonpos.mp (le_trans (le_max_left _ _) hm.le)

noncomputable def mirror (n : Plane) (s : ℝ) : Plane ≃ᵃⁱ[ℝ] Plane :=
  (Submodule.reflection ((ℝ ∙ n)ᗮ)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst (𝕜 := ℝ) ((2*s) • n))

theorem mirror_apply {n : Plane} (hn : ‖n‖=1) (s : ℝ) (x : Plane) :
    mirror n s x = x+(2*(s-⟪n,x⟫)) • n := by
  change ((ℝ ∙ n)ᗮ).reflection x+(2*s) • n=_
  simp only [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,hn]
  module

theorem mirror_coordinate {n : Plane} (hn : ‖n‖=1) (s : ℝ) (x : Plane) :
    ⟪n,mirror n s x⟫ = 2*s-⟪n,x⟫ := by
  rw [mirror_apply hn,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  ring

theorem mirror_involutive {n : Plane} (hn : ‖n‖=1) (s : ℝ) : Involutive (mirror n s) := by
  intro x
  rw [mirror_apply hn s (mirror n s x),mirror_coordinate hn,mirror_apply hn]
  module

theorem mirror_norm_sq {n : Plane} (hn : ‖n‖=1) (s : ℝ) (x : Plane) :
    ‖mirror n s x‖^2-‖x‖^2 = 4*s*(s-⟪n,x⟫) := by
  rw [mirror_apply hn,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    hn, mul_one,sq_abs,real_inner_comm x n]
  ring

theorem mirror_far_mem {n : Plane} (hn : ‖n‖=1) {K : Set Plane} (hconv : Convex ℝ K)
    (hsym : MapsTo (mirror n 0) K K) {s : ℝ} (hs : 0 < s) {x : Plane} (hx : x ∈ K)
    (hfar : s ≤ ⟪n,x⟫) : mirror n s x ∈ K := by
  let a := ⟪n,x⟫
  have ha : 0 < a := hs.trans_le hfar
  have hcoef : s/a ≤ 1 := (div_le_one ha).2 hfar
  have h := hconv hx (hsym hx) (a := s/a) (b := 1-s/a)
    (div_nonneg hs.le ha.le) (sub_nonneg.mpr hcoef) (by ring)
  rw [mirror_apply hn] at h ⊢
  have he : (s/a) • x+(1-s/a) • (x+(2*(0-a)) • n) = x+(2*(s-a)) • n := by
    rw [smul_add,smul_smul,← add_assoc,← add_smul]
    rw [show s/a+(1-s/a)=1 by ring,one_smul]
    congr 2
    field_simp
    ring
  exact he ▸ h

theorem mirror_gap_conull {n : Plane} (hn : ‖n‖=1) (s : ℝ) :
    ∀ᵐ x : Plane, ⟪n,x⟫ ≠ s := by
  let A := AffineSubspace.mk' (s • n) (LinearMap.ker (InnerProductSpace.toDual ℝ Plane n).toLinearMap)
  have heq (x : Plane) : x ∈ A ↔ ⟪n,x⟫ = s := by
    rw [AffineSubspace.mem_mk']
    change ⟪n,x-s • n⟫=0 ↔ _
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    simp [sub_eq_zero]
  have htop : A ≠ ⊤ := by
    intro h
    have hmem : (s+1) • n ∈ A := h ▸ AffineSubspace.mem_top ℝ _ _
    have hcontra := (heq _).mp hmem
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hn] at hcontra
    linarith
  have hz := Measure.addHaar_affineSubspace volume A htop
  have hz' : ∀ᵐ x ∂(volume : Measure Plane), x ∉ A := ae_iff.mpr (by simpa using hz)
  exact hz'.mono fun x hx hh => hx ((heq x).mpr hh)

theorem mirror_halves {n : Plane} (hn : ‖n‖=1) (s : ℝ) :
    let F := {x : Plane | ⟪n,x⟫ < s}
    MeasurableSet F ∧ Disjoint F (mirror n s '' F) ∧ ∀ᵐ x, x ∈ F ∪ mirror n s '' F := by
  let F := {x : Plane | ⟪n,x⟫ < s}
  have hmem (x) : x ∈ mirror n s '' F ↔ s<⟪n,x⟫ := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      change ⟪n,y⟫<s at hy
      rw [mirror_coordinate hn]
      linarith
    · intro hx
      refine ⟨mirror n s x,?_,mirror_involutive hn s x⟩
      change ⟪n,mirror n s x⟫<s
      rw [mirror_coordinate hn]; linarith
  refine ⟨measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const,?_,?_⟩
  · exact disjoint_left.mpr fun x hx h => (hmem x |>.mp h).not_gt hx
  · filter_upwards [mirror_gap_conull hn s] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact Or.inl h
    · exact Or.inr ((hmem x).mpr h)

theorem strict_radial_weight {n : Plane} (hn : ‖n‖=1) {s : ℝ} (hs : 0 < s)
    {x : Plane} (hx : ⟪n,x⟫ < s) :
    -‖mirror n s x‖^2 < -‖x‖^2 := by
  have h := mirror_norm_sq hn s x
  linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<4) hs) (sub_pos.mpr hx)]

theorem measurable_sort (e : Plane ≃ᵃⁱ[ℝ] Plane) {F : Set Plane} (hF : MeasurableSet F)
    {f : Plane → ℝ} (hf : Measurable f) : Measurable (sort e F f) := by
  classical
  exact (hf.max (hf.comp e.continuous.measurable)).piecewise hF (hf.min (hf.comp e.continuous.measurable))

theorem sort_integral (e : Plane ≃ᵃⁱ[ℝ] Plane) (hinvol : Involutive e)
    {F : Set Plane} (hF : MeasurableSet F) (hd : Disjoint F (e '' F))
    (hcover : ∀ᵐ x, x ∈ F ∪ e '' F) {φ : ℝ → ℝ} (g : Plane → ℝ)
    (hg : Measurable g) (hφ : Measurable φ) (hi : Integrable (fun x => φ (g x))) :
    (∫ x, φ (sort e F g x)) = ∫ x, φ (g x) := by
  have hcomp := ((rigid_measurePreserving e).integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hi
  have hi' : Integrable (fun x => φ (sort e F g x)) := (hi.norm.add hcomp.norm).mono'
    (hφ.comp (measurable_sort e hF hg)).aestronglyMeasurable (by
      filter_upwards with x
      change ‖φ (sort e F g x)‖ ≤ ‖φ (g x)‖+‖φ (g (e x))‖
      by_cases hx : x ∈ F <;> rcases le_total (g x) (g (e x)) with h | h <;>
        simp [sort,hx,h])
  rw [split_reflection e hF hd hcover _ hi',split_reflection e hF hd hcover _ hi]
  apply setIntegral_congr_fun hF
  intro x hx
  have hex : e x ∉ F := fun hf => disjoint_left.mp hd hf (mem_image_of_mem _ hx)
  rcases le_total (g x) (g (e x)) with h | h <;> simp [sort,hx,hex,hinvol x,h,add_comm]

end BlaschkeLebesgue.Polarization

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ContDiff

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.Polarization

noncomputable def rise (ε y : ℝ) : ℝ := Real.smoothTransition ((y-ε)/ε)

noncomputable def clip (ε t : ℝ) : ℝ := ∫ y in ε..t, rise ε y

theorem smooth_rise (ε : ℝ) : ContDiff ℝ ∞ (rise ε) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem clip_deriv (ε t : ℝ) : HasDerivAt (clip ε) (rise ε t) t := by
  have hc := (smooth_rise ε).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem smooth_clip (ε : ℝ) : ContDiff ℝ ∞ (clip ε) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (clip_deriv ε x).differentiableAt,?_⟩
  simpa only [funext (fun x => (clip_deriv ε x).deriv)] using smooth_rise ε

theorem clip_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε) : clip ε t=0 := by
  have h : (∫ y in ε..t, rise ε y) = ∫ _y in ε..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_ge ht] at hy
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) hε.le)
  simpa [clip] using h

theorem clip_bounds {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    0 ≤ clip ε t ∧ clip ε t ≤ max 0 t ∧ max 0 t-2*ε ≤ clip ε t := by
  by_cases ht : t ≤ ε
  · rw [clip_zero hε ht]
    exact ⟨le_rfl,le_max_left _ _,by rcases le_total 0 t with h | h <;> simp [h] <;> linarith⟩
  have he : ε ≤ t := le_of_not_ge ht
  have ht0 := hε.le.trans he
  have hcont := (smooth_rise ε).continuous
  have hpos : 0 ≤ clip ε t := intervalIntegral.integral_nonneg_of_forall he fun _ => Real.smoothTransition.nonneg _
  have hupper : clip ε t ≤ ∫ _y in ε..t, (1:ℝ) :=
    intervalIntegral.integral_mono_on he (hcont.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
      (fun _ _ => Real.smoothTransition.le_one _)
  rw [max_eq_right ht0]
  refine ⟨hpos,by simp at hupper; linarith,?_⟩
  by_cases h2 : t ≤ 2*ε
  · linarith
  have h2' := le_of_not_ge h2
  have hconst : (∫ y in 2*ε..t, rise ε y) = ∫ _y in 2*ε..t, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le h2'] at hy
    exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith [hy.1]))
  have hfirst : 0 ≤ clip ε (2*ε) := intervalIntegral.integral_nonneg_of_forall
    (by linarith) fun _ => Real.smoothTransition.nonneg _
  rw [clip,←intervalIntegral.integral_add_adjacent_intervals (b := 2*ε)
    (hcont.intervalIntegrable ..) (hcont.intervalIntegrable ..),hconst]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  change 0 ≤ ∫ y in ε..2*ε,rise ε y at hfirst
  linarith

noncomputable def smoothSort (n : Plane) (s ε : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  if ⟪n,x⟫<s then f x+clip ε (f (mirror n s x)-f x) else f x-clip ε (f x-f (mirror n s x))

theorem smooth_sort {n : Plane} (hn : ‖n‖=1) (s : ℝ) {ε : ℝ} (hε : 0<ε)
    (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (smoothSort n s ε f) := by
  let e := mirror n s
  have hg := hf.comp e.toAffineIsometry.toContinuousAffineMap.contDiff
  have hlow := hf.add ((smooth_clip ε).comp (hg.sub hf))
  have hhigh := hf.sub ((smooth_clip ε).comp (hf.sub hg))
  have hc : Continuous (fun x : Plane => ⟪n,x⟫) := continuous_const.inner continuous_id
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_trichotomy ⟪n,x⟫ s with hx | hx | hx
  · apply hlow.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_lt_const hx] with y hy
    exact if_pos hy
  · have hx' : e x=x := by simp [e,mirror_apply hn,hx]
    have hh : ContinuousAt (fun y => |f (e y)-f y|) x := (hg.continuous.sub hf.continuous).abs.continuousAt
    have he := hh.eventually_lt_const (show |f (e x)-f x|<ε by simpa [hx'] using hε)
    apply (hf.contDiffAt).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    have hl := (abs_lt.mp hy).2.le
    have hr : f y-f (e y) ≤ ε := by linarith [(abs_lt.mp hy).1]
    by_cases hz : ⟪n,y⟫<s
    · simp only [smoothSort, if_pos hz, show clip ε (f (mirror n s y)-f y)=0 from clip_zero hε hl, add_zero]
    · simp only [smoothSort, if_neg hz, show clip ε (f y-f (mirror n s y))=0 from clip_zero hε hr, sub_zero]
  · apply hhigh.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_const_lt hx] with y hy
    exact if_neg hy.not_gt

theorem smoothSort_nonneg {n : Plane} (s : ℝ) {ε : ℝ} (hε : 0<ε)
    {f : Plane → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Plane) : 0 ≤ smoothSort n s ε f x := by
  unfold smoothSort
  split_ifs
  · exact add_nonneg (hf _) (clip_bounds hε _).1
  · have h := (clip_bounds hε (f x-f (mirror n s x))).2.1
    rcases le_total (f x) (f (mirror n s x)) with hh | hh
    · rw [max_eq_left (sub_nonpos.mpr hh)] at h
      linarith [hf x]
    · rw [max_eq_right (sub_nonneg.mpr hh)] at h
      linarith [hf (mirror n s x)]

theorem smoothSort_error (n : Plane) (s : ℝ) {ε : ℝ} (hε : 0<ε)
    (f : Plane → ℝ) (x : Plane) :
    |smoothSort n s ε f x-sort (mirror n s) {y : Plane | ⟪n,y⟫<s} f x| ≤ 2*ε := by
  have hl := clip_bounds hε (f (mirror n s x)-f x)
  have hr := clip_bounds hε (f x-f (mirror n s x))
  simp only [smoothSort,sort,mem_ofPred_eq]
  by_cases hx : ⟪n,x⟫<s <;> rcases le_total (f x) (f (mirror n s x)) with h | h <;>
    simp only [hx,if_true,if_false,max_eq_left h,max_eq_right h,min_eq_left h,min_eq_right h,
      max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)] at * <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem smoothSort_carrier {n : Plane} (hn : ‖n‖=1) {s : ℝ} (hs : 0<s) {K : Set Plane}
    (hconv : Convex ℝ K) (hsym : MapsTo (mirror n 0) K K) {f : Plane → ℝ}
    (hnon : ∀ x, 0 ≤ f x) (hc : HasCompactSupport f) (hin : tsupport f ⊆ interior K) :
    ∃ S : Set Plane, IsCompact S ∧ S ⊆ interior K ∧
      (∀ ε : ℝ, 0<ε → tsupport (smoothSort n s ε f) ⊆ S) ∧
      tsupport (sort (mirror n s) {y : Plane | ⟪n,y⟫<s} f) ⊆ S := by
  let e := mirror n s
  let far := {x : Plane | s ≤ ⟪n,x⟫}
  let C := tsupport f ∪ e '' (tsupport f ∩ far)
  have hcl : IsClosed far := isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hC : IsCompact C := hc.union ((hc.inter_right hcl).image e.continuous)
  have hSymInt : MapsTo (mirror n 0) (interior K) (interior K) := by
    have him : mirror n 0 '' interior K ⊆ K := (hsym.mono_left interior_subset).image_subset
    intro x hx
    exact interior_maximal him ((mirror n 0).toHomeomorph.isOpenMap _ isOpen_interior) ⟨x,hx,rfl⟩
  have hCin : C ⊆ interior K := by
    refine union_subset hin ?_
    rintro _ ⟨x,⟨hx,hfar⟩,rfl⟩
    exact mirror_far_mem hn hconv.interior hSymInt hs (hin hx) hfar
  have outside {x : Plane} (hx : x ∉ C) : f x=0 ∧ (⟪n,x⟫<s → f (e x)=0) := by
    refine ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inl h)),?_⟩
    intro hxl
    apply image_eq_zero_of_notMem_tsupport
    intro he
    apply hx
    refine Or.inr ⟨e x,⟨he,?_⟩,mirror_involutive hn s x⟩
    change s ≤ ⟪n,mirror n s x⟫
    rw [mirror_coordinate hn]; linarith
  refine ⟨C,hC,hCin,?_,?_⟩
  · intro ε hε
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hout
    obtain ⟨hzero,hnear⟩ := outside hout
    apply hx
    by_cases hxl : ⟪n,x⟫<s
    · simp [smoothSort,hxl,hzero,show f (mirror n s x)=0 from hnear hxl,clip_zero hε hε.le]
    · have hz : f x-f (e x) ≤ ε := by linarith [hnon (e x)]
      rw [smoothSort,if_neg hxl,clip_zero hε hz,sub_zero,hzero]
  · apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hout
    obtain ⟨hzero,hnear⟩ := outside hout
    apply hx
    by_cases hxl : ⟪n,x⟫<s
    · simp [sort,hxl,hzero,show f (mirror n s x)=0 from hnear hxl]
    · simp [sort,hxl,hzero,hnon]

private theorem pair_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p k : ℝ} (hp : 1 ≤ p) (hk : 0 ≤ k) (hk1 : k ≤ 1) (A B : E) :
    ‖(1-k) • A+k • B‖^p+‖k • A+(1-k) • B‖^p ≤ ‖A‖^p+‖B‖^p := by
  have one_side {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b=1) :
      ‖a • A+b • B‖^p ≤ a*‖A‖^p+b*‖B‖^p := by
    have hN := norm_add_le (a • A) (b • B)
    rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb] at hN
    exact (Real.rpow_le_rpow (norm_nonneg _) hN (by linarith)).trans
      ((convexOn_rpow hp).2 (norm_nonneg A) (norm_nonneg B) ha hb ht)
  have h1 := one_side (sub_nonneg.mpr hk1) hk (by ring)
  have h2 := one_side hk (sub_nonneg.mpr hk1) (by ring)
  linarith

theorem paired_fderiv {n : Plane} (hn : ‖n‖=1) (s : ℝ) {ε : ℝ} (hε : 0<ε)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {p : ℝ} (hp : 1 ≤ p)
    {x : Plane} (hx : ⟪n,x⟫<s) :
    ‖fderiv ℝ (smoothSort n s ε f) x‖^p+‖fderiv ℝ (smoothSort n s ε f) (mirror n s x)‖^p ≤
      ‖fderiv ℝ f x‖^p+‖fderiv ℝ f (mirror n s x)‖^p := by
  let e := mirror n s
  let w := smoothSort n s ε f
  let a := f
  let b := f ∘ e
  let A := fderiv ℝ a x
  let B := fderiv ℝ b x
  let k := rise ε (b x-a x)
  have hlow : ∀ᶠ y in 𝓝 x, ⟪n,y⟫<s := (continuous_const.inner continuous_id).continuousAt.eventually_lt_const hx
  have hwl : w =ᶠ[𝓝 x] (fun y => a y+clip ε (b y-a y)) :=
    hlow.mono fun y hy => if_pos hy
  have hwh : (w ∘ e) =ᶠ[𝓝 x] (fun y => b y-clip ε (b y-a y)) := by
    filter_upwards [hlow] with y hy
    have hy' : ¬⟪n,e y⟫<s := by rw [show ⟪n,e y⟫=2*s-⟪n,y⟫ from mirror_coordinate hn s y]; linarith
    simp only [Function.comp_apply,w,smoothSort,if_neg hy',e,mirror_involutive hn s y,a,b]
  have ha : HasFDerivAt a A x := ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
  have hb : HasFDerivAt b B x := (((hf.comp e.toAffineIsometry.toContinuousAffineMap.contDiff).differentiable
    (by simp)).differentiableAt).hasFDerivAt
  have hβ := (clip_deriv ε (b x-a x)).comp_hasFDerivAt x (hb.fun_sub ha)
  have h1 : fderiv ℝ w x=(1-k) • A+k • B := by
    have he := (ha.fun_add hβ).fderiv
    simp only [Function.comp_def] at he
    rw [hwl.fderiv_eq,he]
    dsimp only [k]
    module
  have h2 : fderiv ℝ (w ∘ e) x=k • A+(1-k) • B := by
    have he := (hb.fun_sub hβ).fderiv
    simp only [Function.comp_def] at he
    rw [hwh.fderiv_eq,he]
    dsimp only [k]
    module
  have hwu := BlaschkeLebesgue.Caps.rigid_fderiv_norm e (smooth_sort hn s hε f hf) x
  have hbu := BlaschkeLebesgue.Caps.rigid_fderiv_norm e hf x
  change ‖fderiv ℝ w x‖^p+‖fderiv ℝ w (e x)‖^p ≤ ‖A‖^p+‖fderiv ℝ f (e x)‖^p
  rw [←hwu,←hbu,h1,h2]
  exact pair_energy hp (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) A B

set_option maxHeartbeats 1200000 in
theorem smoothSort_energy {n : Plane} (hn : ‖n‖=1) (s : ℝ) {ε : ℝ} (hε : 0<ε)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hwc : HasCompactSupport (smoothSort n s ε f)) {p : ℝ} (hp : 1 ≤ p) :
    (∫ x, ‖fderiv ℝ (smoothSort n s ε f) x‖^p) ≤ ∫ x, ‖fderiv ℝ f x‖^p := by
  let F := {x : Plane | ⟪n,x⟫<s}
  let e := mirror n s
  let w := smoothSort n s ε f
  have hp0 : 0<p := by linarith
  have hi (g : Plane → ℝ) (h : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      Integrable (fun x => ‖fderiv ℝ g x‖^p) :=
    ((h.continuous_fderiv (by simp)).norm.rpow_const (fun _ => Or.inr hp0.le)).integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).norm.comp_left (g := (·^p)) (by simp [Real.zero_rpow hp0.ne']))
  have hw := hi w (smooth_sort hn s hε f hf) hwc
  have hf' := hi f hf hc
  obtain ⟨hF,hd,hcover⟩ := mirror_halves hn s
  have hmirror := (BlaschkeLebesgue.Caps.rigid_measurePreserving e).integrable_comp_emb
    e.toHomeomorph.measurableEmbedding (g := fun x => ‖fderiv ℝ f x‖^p)
  have hmirror' := (BlaschkeLebesgue.Caps.rigid_measurePreserving e).integrable_comp_emb
    e.toHomeomorph.measurableEmbedding (g := fun x => ‖fderiv ℝ w x‖^p)
  rw [split_reflection e hF hd hcover _ hw,split_reflection e hF hd hcover _ hf']
  apply integral_mono_ae (hw.add (hmirror'.mpr hw)).integrableOn (hf'.add (hmirror.mpr hf')).integrableOn
  filter_upwards [ae_restrict_mem (μ := volume) hF] with x hx
  exact paired_fderiv hn s hε hf hp hx

end BlaschkeLebesgue.Polarization

end

section

open Set Metric Filter Function MeasureTheory Topology

open scoped ContDiff ENNReal NNReal RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.TrialMollification BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.MixedBoundaryTests

private theorem compact_lp_limit {E : Type*} [NormedAddCommGroup E]
    {S : Set Plane} (hS : IsCompact S) {M p : ℝ} (hM : 0≤M) (hp : 0<p)
    {f : ℕ → Plane → E} (hf : ∀ i, Continuous (f i)) (hb : ∀ i x, ‖f i x‖ ≤ M)
    (hs : ∀ i, tsupport (f i) ⊆ S) {u : Plane → E}
    (ht : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (u x))) :
    MemLp u (ENNReal.ofReal p) volume ∧
      Tendsto (fun i => lpNorm (f i-u) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let q := ENNReal.ofReal p
  let b := S.indicator (fun _ => M)
  have hm : MemLp b q volume := memLp_indicator_const q hS.measurableSet M (Or.inr hS.measure_lt_top.ne)
  have hb' (i x) : ‖f i x‖ ≤ b x := by
    by_cases hx : x∈S
    · simpa only [b,indicator_of_mem hx] using hb i x
    · simp only [b,indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (fun h => hx (hs i h)),norm_zero,le_refl]
  have hum := aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hf i).aestronglyMeasurable) ht
  have hu : ∀ᵐ x, ‖u x‖ ≤ b x := ht.mono fun x hx => le_of_tendsto hx.norm (.of_forall fun i => hb' i x)
  have hbound (i) : ∀ᵐ x, ‖(f i-u) x‖ ≤ 2*b x := hu.mono fun x hx =>
    (norm_sub_le _ _).trans (by linarith [hb' i x])
  have hab (x) : |2*b x| = 2*b x := abs_of_nonneg (mul_nonneg zero_le_two (S.indicator_nonneg (fun _ _ => hM) x))
  have hi : Integrable (fun x => (2*b x)^p) := by
    have h := (hm.const_smul (2:ℝ)).integrable_norm_rpow (by simp [q,hp]) (by simp [q])
    simpa only [q,ENNReal.toReal_ofReal hp.le,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,
      hab] using h
  have hd : Tendsto (fun i => ∫ x, ‖(f i-u) x‖^p) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (fun x => (2*b x)^p)
      (fun i => (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (((hf i).aestronglyMeasurable.sub hum).norm))
      hi (fun i => (hbound i).mono fun x hx => (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).trans_le
        (Real.rpow_le_rpow (norm_nonneg _) hx hp.le)) (f := fun _ => (0:ℝ))
      (ht.mono fun x hx => by simpa only [Pi.sub_apply,sub_self,norm_zero,Real.zero_rpow hp.ne'] using
        ((hx.sub_const (u x)).norm.rpow_const (p := p) (Or.inr hp.le)))
    simpa only [integral_zero] using H
  refine ⟨hm.mono' hum hu,?_⟩
  have H := hd.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.mpr hp.le))
  rw [Real.zero_rpow (inv_ne_zero hp.ne')] at H
  apply H.congr
  intro n
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hp]) (by simp) ((hf n).aestronglyMeasurable.sub hum),
    ENNReal.toReal_ofReal hp.le]

theorem zeroTrace_of_piecewise {K : Set Plane} {u : Plane → ℝ} {C : ℝ≥0}
    (hlip : LipschitzWith C u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ interior K)
    (hpiece : ∀ᵐ x, ∃ g : Plane → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ u =ᶠ[𝓝 x] g)
    {p : ℝ} (hp : 0<p) : ZeroTraceTrial K p u (fderiv ℝ u) := by
  let φ (n : ℕ) : ContDiffBump (0:Plane) := ⟨(1/(n+1:ℝ))/2,1/(n+1:ℝ),by positivity,half_lt_self (by positivity)⟩
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let w (n : ℕ) := smooth (φ n) u
  have hw (n) : ContDiff ℝ ∞ (w n) := contDiff_smooth _ hlip.continuous
  let S := cthickening 1 (tsupport u)
  have hS : IsCompact S := hc.isCompact.cthickening
  have hwS (n) : tsupport (w n) ⊆ S := (tsupport_smooth_subset _ _).trans (cthickening_mono (by
    change 1/(n+1:ℝ) ≤ 1
    rw [div_le_iff₀ (by positivity)]
    simp) _)
  have hGrad := compact_lp_limit hS C.coe_nonneg hp (fun n => (hw n).continuous_fderiv (by simp))
    (fun n x => norm_fderiv_le_of_lipschitz ℝ (lipschitz_smooth (φ n) hlip) (x₀ := x))
    (fun n => (tsupport_fderiv_subset ℝ).trans (hwS n))
    (hpiece.mono fun x ⟨g,hg,hc',he⟩ => tendsto_fderiv_smooth ht hg hc' he)
  obtain ⟨M,hM⟩ := hc.isCompact.exists_bound_of_continuousOn hlip.continuous.continuousOn
  have hB (x : Plane) : ‖u x‖ ≤ max M 0 := by
    by_cases hx : x ∈ tsupport u
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]; exact le_max_right _ _
  have hVal := compact_lp_limit hS (le_max_right M 0) hp (fun n => (hw n).continuous) (fun n x => by
    simpa [w,smooth] using dist_convolution_le (le_max_right M 0)
      ((φ n).support_normed_eq (μ := volume)).subset (φ n).nonneg_normed (φ n).integral_normed
      hlip.continuous.aestronglyMeasurable (x₀ := x) (z₀ := 0) (fun y _ => by simpa using hB y)) hwS
    (Eventually.of_forall (ContDiffBump.convolution_tendsto_right_of_continuous ht hlip.continuous))
  obtain ⟨δ,hδ,hδs⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_interior hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hδ)
  refine ⟨hVal.1,hGrad.1,fun n => w (n+N),fun n => ⟨hw _,(tsupport_smooth_subset _ _).trans
    ((cthickening_mono (hN (n+N) (by omega)).le _).trans hδs)⟩,?_,?_⟩
  · exact hVal.2.comp (tendsto_add_atTop_nat N)
  · exact hGrad.2.comp (tendsto_add_atTop_nat N)

theorem zeroTrace_of_limit {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : ℕ → Plane → ℝ} {G : ℕ → Plane → Plane →L[ℝ] ℝ}
    (h : ∀ i, ZeroTraceTrial K p (u i) (G i))
    {v : Plane → ℝ} {H : Plane → Plane →L[ℝ] ℝ}
    (hv : MemLp v (ENNReal.ofReal p) volume) (hH : MemLp H (ENNReal.ofReal p) volume)
    (hu : Tendsto (fun i => lpNorm (u i-v) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hG : Tendsto (fun i => lpNorm (G i-H) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    ZeroTraceTrial K p v H := by
  let q := ENNReal.ofReal p
  have hq : 1≤q := ENNReal.one_le_ofReal.mpr hp
  let δ (i : ℕ) : ℝ := 1/(i+1:ℝ)
  have hd (i) : 0<δ i := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (i) : ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
      lpNorm (f-u i) q volume < δ i ∧ lpNorm (fderiv ℝ f-G i) q volume < δ i := by
    obtain ⟨_,_,f,hf,hv',hg'⟩ := h i
    obtain ⟨j,hj⟩ := ((hv'.eventually_lt_const (hd i)).and (hg'.eventually_lt_const (hd i))).exists
    exact ⟨f j,(hf j).1,(hf j).2,hj⟩
  choose f hf hs hv' hg' using pick
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hs i).trans interior_subset)
  refine ⟨hv,hH,f,fun i => ⟨hf i,hs i⟩,?_,?_⟩
  · apply squeeze_zero (fun _ => lpNorm_nonneg) (g := fun i => δ i + lpNorm (u i-v) q volume)
    · intro i
      exact (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub ((hf i).continuous.memLp_of_hasCompactSupport (hc i))
        (h i).1 hq).trans (add_le_add (hv' i).le le_rfl)
    · simpa only [add_zero] using hδ.add hu
  · apply squeeze_zero (fun _ => lpNorm_nonneg) (g := fun i => δ i + lpNorm (G i-H) q volume)
    · intro i
      exact (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub ((hf i).continuous_fderiv (by simp) |>.memLp_of_hasCompactSupport
        ((hc i).fderiv ℝ)) (h i).2.1 hq).trans (add_le_add (hg' i).le le_rfl)
    · simpa only [add_zero] using hδ.add hG

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Function Metric Filter MeasureTheory Topology

open scoped ContDiff NNReal ENNReal RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.MixedBoundaryTests

noncomputable def evenFold (n x : Plane) : Plane :=
  x + (2*max 0 (-⟪n,x⟫)) • n

theorem evenFold_pos {n x : Plane} (h : 0 ≤ ⟪n,x⟫) : evenFold n x=x := by
  simp [evenFold,max_eq_left (neg_nonpos.mpr h)]

theorem evenFold_neg {n x : Plane} (hn : ‖n‖=1) (h : ⟪n,x⟫ ≤ 0) :
    evenFold n x=mirror n 0 x := by
  simp [evenFold,mirror_apply hn,max_eq_right (neg_nonneg.mpr h)]

theorem evenFold_lipschitz (n : Plane) : ∃ C : ℝ≥0, LipschitzWith C (evenFold n) := by
  let N := InnerProductSpace.toDual ℝ Plane n
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight ((2:ℝ) • n)
  have h := LipschitzWith.id.add (L.lipschitz.comp ((-N).lipschitz.const_max 0))
  refine ⟨1+‖L‖₊*‖-N‖₊,?_⟩
  have heq : evenFold n = fun x => id x + (L ∘ fun y => max 0 ((-N) y)) x := by
    funext x
    change x+(2*max 0 (-⟪n,x⟫)) • n=x+(max 0 (-⟪n,x⟫)) • ((2:ℝ) • n)
    rw [smul_smul,mul_comm]
  rw [heq]
  exact h

theorem even_extension {K : Set Plane} {n : Plane} (hn : ‖n‖=1)
    (hsym : MapsTo (mirror n 0) K K) {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g)
    (hkeep : tsupport g ∩ {x : Plane | 0≤⟪n,x⟫} ⊆ interior K) {p : ℝ} (hp : 0<p) :
    ZeroTraceTrial K p (g ∘ evenFold n) (fderiv ℝ (g ∘ evenFold n)) := by
  let E := mirror n 0
  let S := tsupport g ∩ {x : Plane | 0≤⟪n,x⟫}
  have hS : IsCompact S := hc.inter_right (isClosed_le continuous_const (continuous_const.inner continuous_id))
  have him : MapsTo E (interior K) (interior K) := by
    have h := (hsym.mono_left interior_subset).image_subset
    intro x hx
    exact interior_maximal h (E.toHomeomorph.isOpenMap _ isOpen_interior) ⟨x,hx,rfl⟩
  have supports : tsupport (g ∘ evenFold n) ⊆ S ∪ E '' S := by
    apply closure_minimal _ (hS.isClosed.union (hS.image E.continuous).isClosed)
    intro x hx
    change g (evenFold n x)≠0 at hx
    rcases le_total 0 ⟪n,x⟫ with h | h
    · exact Or.inl ⟨subset_tsupport _ (by simpa only [mem_support,evenFold_pos h] using hx),h⟩
    · have hc' : 0 ≤ ⟪n,E x⟫ := by rw [show E=mirror n 0 by rfl,mirror_coordinate hn]; linarith
      exact Or.inr ⟨E x,⟨subset_tsupport _ (by simpa only [mem_support,evenFold_neg hn h,E] using hx),hc'⟩,
        mirror_involutive hn 0 x⟩
  obtain ⟨C,hC⟩ := evenFold_lipschitz n
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)
  apply zeroTrace_of_piecewise (hD.comp hC) ((hS.union (hS.image E.continuous)).of_isClosed_subset
    (isClosed_tsupport _) supports) (supports.trans (union_subset hkeep (fun _ ⟨x,hx,he⟩ => he ▸ him (hkeep hx)))) _ hp
  have coord : Continuous (fun x : Plane => ⟪n,x⟫) := continuous_const.inner continuous_id
  filter_upwards [mirror_gap_conull hn 0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨g ∘ E,(hg.comp E.toAffineIsometry.toContinuousAffineMap.contDiff).of_le (by simp),
      hc.comp_homeomorph E.toHomeomorph,?_⟩
    filter_upwards [coord.continuousAt.eventually_lt_const h] with y hy
    simp only [Function.comp_apply,evenFold_neg hn hy.le,E]
  · refine ⟨g,hg.of_le (by simp),hc,?_⟩
    filter_upwards [coord.continuousAt.eventually_const_lt h] with y hy
    simp only [Function.comp_apply,evenFold_pos hy.le]

theorem even_gradient {n : Plane} (hn : ‖n‖=1) {g : Plane → ℝ} (hg : Differentiable ℝ g) :
    ∀ᵐ x : Plane, fderiv ℝ (g ∘ evenFold n) x =
      if ⟪n,x⟫<0 then (fderiv ℝ g (mirror n 0 x)).comp
        (mirror n 0).linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap else fderiv ℝ g x := by
  let E := mirror n 0
  have coord : Continuous (fun x : Plane => ⟪n,x⟫) := continuous_const.inner continuous_id
  filter_upwards [mirror_gap_conull hn 0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · have he : g ∘ evenFold n =ᶠ[𝓝 x] g ∘ E := by
      filter_upwards [coord.continuousAt.eventually_lt_const h] with y hy
      simp only [Function.comp_apply,evenFold_neg hn hy.le,E]
    rw [if_pos h,he.fderiv_eq]
    exact ((hg _).hasFDerivAt.comp x (E.toAffineIsometry.toContinuousAffineMap.hasFDerivAt)).fderiv
  · have he : g ∘ evenFold n =ᶠ[𝓝 x] g := by
      filter_upwards [coord.continuousAt.eventually_const_lt h] with y hy
      simp only [Function.comp_apply,evenFold_pos hy.le]
    rw [if_neg h.not_gt,he.fderiv_eq]

theorem smooth_half_test {e : Plane ≃ᵃⁱ[ℝ] Plane} {φ : Plane → ℝ} (hφ : Continuous φ)
    (hfix : ∀ x, φ x=0 → e x=x) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    {J : ℝ × ℝ → ℝ} (hJ : ContDiff ℝ ∞ J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a| ≤ δ → J (a,b)=0) :
    ContDiff ℝ ∞ (fun x => if 0<φ x then J (f x,f (e x)) else 0) := by
  have hg := hJ.comp (hf.prodMk (hf.comp e.toAffineIsometry.toContinuousAffineMap.contDiff))
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_trichotomy 0 (φ x) with h | h | h
  · apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hφ.continuousAt.eventually_const_lt h] with y hy using if_pos hy
  · have he : e x=x := hfix x h.symm
    have hc : Continuous (fun y => |f (e y)-f y|) := ((hf.continuous.comp e.continuous).sub hf.continuous).abs
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_lt_const (show |f (e x)-f x|<δ by simpa [he] using hδ)] with y hy
    split_ifs
    · exact hflat _ _ hy.le
    · rfl
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hφ.continuousAt.eventually_lt_const h] with y hy using if_neg hy.not_gt

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Function Metric Filter MeasureTheory Topology

open scoped ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.Polarization

open BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

namespace BlaschkeLebesgue.MixedBoundaryTests

structure Cell (K : Set Plane) where
  a : Plane
  b : Plane
  q : Plane
  c : Plane
  independent : LinearIndependent ℝ ![a-q,b-q]
  fixed_q : bisect a b q=q
  fixed_c : bisect a b c=c
  body_inside : interior K ⊆ ball c 1
  cone_inside : chordCone q a b ∩ ball c 1 ⊆ interior K

noncomputable def actualCell {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) : Cell (circularHexagon r u) where
  a := (1-r) • u i.val.1
  b := (-r) • u i.val.2
  q := axisPoint r (u i.val.1)
  c := sideCenter r u i
  independent := independent_axes hlo hhi hu i
  fixed_q := (side_reflection hlo hhi hu i).2.2.1
  fixed_c := (side_reflection hlo hhi hu i).2.2.2.1
  body_inside := by rw [hexagon_interior_eq_balls hlo hhi hu]; exact iInter_subset _ i
  cone_inside := chordCone_inside hlo hhi hu i

namespace Cell

variable {K : Set Plane} (D : Cell K)

noncomputable def X (i : Fin 2) (x : Plane) : ℝ := coeff D.independent i (x-D.q)

noncomputable abbrev E := bisect D.a D.b

theorem smooth_X (i : Fin 2) : ContDiff ℝ ∞ (D.X i) :=
  (coeff D.independent i).contDiff.comp (contDiff_id.sub contDiff_const)

noncomputable def halfTest (i : Fin 2) (J : ℝ×ℝ→ℝ) (f : Plane→ℝ) (x : Plane) : ℝ :=
  if D.X i x < D.X (1-i) x then J (f x,f (D.E x)) else 0

theorem halfTest_smooth (i : Fin 2) {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J)
    {δ : ℝ} (hδ : 0<δ) (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0)
    {f : Plane→ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D.halfTest i J f) := by
  have hx (x) : D.X (1-i) x-D.X i x=0 → D.E x=x := by
    intro he
    apply coeff_equal_fixed D.independent D.fixed_q
    fin_cases i <;> change _-_ = 0 at he
    · exact (sub_eq_zero.mp he).symm
    · exact sub_eq_zero.mp he
  change ContDiff ℝ ∞ (fun x => if D.X i x < D.X (1-i) x then J (f x,f (D.E x)) else 0)
  simpa only [Pi.sub_apply,sub_pos] using smooth_half_test
    ((D.smooth_X (1-i)).continuous.sub (D.smooth_X i).continuous) hx hf hJ hδ hflat

private theorem support_disk {f : Plane→ℝ} (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior K) :
    let S := tsupport f ∪ D.E ⁻¹' tsupport f
    IsCompact S ∧ S ⊆ ball D.c 1 := by
  refine ⟨hc.union (D.E.toHomeomorph.isCompact_preimage.mpr hc),?_⟩
  apply union_subset (hs.trans D.body_inside)
  intro x hx
  have hd := D.body_inside (hs hx)
  change dist (D.E x) D.c<1 at hd
  rwa [← D.fixed_c,D.E.dist_map] at hd

private theorem halfTest_support (i : Fin 2) {f : Plane→ℝ} {J : ℝ×ℝ→ℝ} (h0 : J (0,0)=0) :
    tsupport (D.halfTest i J f) ⊆ (tsupport f ∪ D.E ⁻¹' tsupport f) ∩
      {x | D.X i x ≤ D.X (1-i) x} := by
  apply closure_minimal _
    (((isClosed_tsupport _).union ((isClosed_tsupport _).preimage D.E.continuous)).inter
      (isClosed_le (D.smooth_X i).continuous (D.smooth_X (1-i)).continuous))
  rintro x hx
  change (if D.X i x < D.X (1-i) x then J (f x,f (D.E x)) else 0) ≠ 0 at hx
  split_ifs at hx with h
  · refine ⟨?_,h.le⟩
    by_contra! ho
    have h1 : x∉tsupport f := fun hz => ho (Or.inl hz)
    have h2 : D.E x∉tsupport f := fun hz => ho (Or.inr hz)
    exact hx (by rw [image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2,h0])
  · exact False.elim (hx rfl)

theorem signed_test {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) {f : Plane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior K)
    {χ : ℝ→ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ t≤0, χ t=0) :
    let v := fun x => χ (D.X 0 x)*D.halfTest 0 J f x
    ContDiff ℝ ∞ v ∧ tsupport v ⊆ interior K := by
  let v := fun x => χ (D.X 0 x)*D.halfTest 0 J f x
  have h0 := hflat 0 0 (by simpa using hδ.le)
  have hS := D.support_disk hc hs
  have hH := D.halfTest_support 0 h0 (f := f)
  refine ⟨(hχ.comp (D.smooth_X 0)).mul (D.halfTest_smooth 0 hJ hδ hflat hf),?_⟩
  have hv : tsupport v ⊆ {x | 0 ≤ D.X 0 x} := by
    apply closure_minimal _ (isClosed_le continuous_const (D.smooth_X 0).continuous)
    intro x hx
    change 0≤D.X 0 x
    by_contra! hx'
    change χ (D.X 0 x)*D.halfTest 0 J f x ≠ 0 at hx
    exact hx (by rw [hχ0 _ hx'.le,zero_mul])
  intro x hx
  have hh : x∈tsupport (D.halfTest 0 J f) := tsupport_mul_subset_right hx
  have hB : x∈innerCone D.q D.a D.b := (mem_inner_iff D.independent).mpr ⟨hv hx,(hH hh).2⟩
  exact D.cone_inside ⟨half_subset_cone _ _ _ hB,hS.2 (hH hh).1⟩

theorem even_test {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) {f : Plane→ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior K) {n : Plane} (hn : ‖n‖=1)
    (hsym : MapsTo (mirror n 0) K K) (hside : ∀ x, 0≤⟪n,x⟫ → 0≤D.X 1 x) {p : ℝ} (hp : 0<p) :
    let v := D.halfTest 1 J f ∘ evenFold n
    ZeroTraceTrial K p v (fderiv ℝ v) := by
  have h0 := hflat 0 0 (by simpa using hδ.le)
  have hS := D.support_disk hc hs
  have hH := D.halfTest_support 1 h0 (f := f)
  apply even_extension hn hsym (D.halfTest_smooth 1 hJ hδ hflat hf)
    (hS.1.of_isClosed_subset (isClosed_tsupport _) (hH.trans inter_subset_left)) _ hp
  rintro x ⟨hx,hnx⟩
  have hh := hH hx
  have ht := hside x hnx
  have hs' : D.X 1 x ≤ D.X 0 x := hh.2
  exact D.cone_inside ⟨⟨_,_,ht.trans hs',ht,coord_expansion D.independent x⟩,hS.2 hh.1⟩

end Cell

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function MeasureTheory Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.MixedBoundaryTests

structure Strong {V : Type} [NormedAddCommGroup V] (p : ℝ) (f : ℕ → Plane → V) (v : Plane → V) : Prop where
  seq_mem : ∀ i, MemLp (f i) (ENNReal.ofReal p) volume
  mem : MemLp v (ENNReal.ofReal p) volume
  lim : Tendsto (fun i => lpNorm (f i-v) (ENNReal.ofReal p) volume) atTop (𝓝 0)

namespace Strong

variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]

variable {p : ℝ} {f : ℕ → Plane → V} {v : Plane → V}

theorem subseq (h : Strong p f v) {σ : ℕ→ℕ} (hσ : StrictMono σ) :
    Strong p (fun i => f (σ i)) v := ⟨fun i => h.seq_mem (σ i),h.mem,h.lim.comp hσ.tendsto_atTop⟩

theorem add {g : ℕ → Plane → V} {w : Plane → V} (h : Strong p f v) (k : Strong p g w) (hp : 1≤p) :
    Strong p (fun i => f i+g i) (v+w) := by
  refine ⟨fun i => (h.seq_mem i).add (k.seq_mem i),h.mem.add k.mem,?_⟩
  apply squeeze_zero (fun _ => lpNorm_nonneg) _ (by simpa only [add_zero] using h.lim.add k.lim)
  intro i
  rw [show f i+g i-(v+w)=(f i-v)+(g i-w) by abel]
  exact lpNorm_add_le ((h.seq_mem i).sub h.mem) (ENNReal.one_le_ofReal.mpr hp)

theorem rigid (h : Strong p f v) (e : Plane ≃ᵃⁱ[ℝ] Plane) :
    Strong p (fun i => f i ∘ e) (v ∘ e) := by
  have he := rigid_measurePreserving e
  refine ⟨fun i => (h.seq_mem i).comp_measurePreserving he,h.mem.comp_measurePreserving he,?_⟩
  apply h.lim.congr
  intro i
  have hd := (h.seq_mem i).sub h.mem
  change lpNorm (f i-v) _ volume = lpNorm ((f i-v) ∘ e) _ volume
  rw [←toReal_eLpNorm hd.1,←toReal_eLpNorm (hd.comp_measurePreserving he).1,eLpNorm_comp_measurePreserving hd.1 he]

theorem field (h : Strong p f v) (A : Plane → V → W) {C : ℝ} (hC : 0≤C)
    (h0 : ∀ x, A x 0=0) (hB : ∀ x a b, ‖A x a-A x b‖ ≤ C*‖a-b‖)
    (hm : ∀ (g : Plane→V), AEStronglyMeasurable g volume → AEStronglyMeasurable (fun x => A x (g x)) volume) :
    Strong p (fun i x => A x (f i x)) (fun x => A x (v x)) := by
  have hM {g : Plane→V} (hg : MemLp g (ENNReal.ofReal p) volume) :
      MemLp (fun x => A x (g x)) (ENNReal.ofReal p) volume := hg.of_le_mul (hm _ hg.1)
    (.of_forall fun x => by simpa only [h0,sub_zero] using hB x (g x) 0)
  refine ⟨fun i => hM (h.seq_mem i),hM h.mem,?_⟩
  apply squeeze_zero (fun _ => lpNorm_nonneg) _ (by simpa only [mul_zero] using h.lim.const_mul C)
  intro i
  exact norm_control hC ((h.seq_mem i).sub h.mem) ((hM (h.seq_mem i)).sub (hM h.mem)).1
    (.of_forall fun x => hB x (f i x) (v x))

theorem comp [NormedSpace ℝ V] [NormedSpace ℝ W] (h : Strong p f v)
    (A : V →L[ℝ] W) : Strong p (fun i => A ∘ f i) (A ∘ v) :=
  h.field (fun _ => A) (norm_nonneg _) (fun _ => A.map_zero) (fun _ a b => by
    rw [←map_sub]; exact A.le_opNorm _) (fun _ hg => A.continuous.comp_aestronglyMeasurable hg)

theorem lipschitz (h : Strong p f v) {A : V→W} {C : ℝ≥0} (hA : LipschitzWith C A) (h0 : A 0=0) :
    Strong p (fun i => A ∘ f i) (A ∘ v) :=
  h.field (fun _ => A) C.coe_nonneg (fun _ => h0) (fun _ a b => by
    simpa only [←dist_eq_norm] using hA.dist_le_mul a b)
    (fun _ hg => hA.continuous.comp_aestronglyMeasurable hg)

theorem pair [NormedSpace ℝ V] [NormedSpace ℝ W] {g : ℕ → Plane → W} {w : Plane → W}
    (h : Strong p f v) (k : Strong p g w) (hp : 1≤p) :
    Strong p (fun i x => (f i x,g i x)) (fun x => (v x,w x)) := by
  have H := (h.comp (ContinuousLinearMap.inl ℝ V W)).add (k.comp (ContinuousLinearMap.inr ℝ V W)) hp
  simpa only [Function.comp_def,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
    Pi.add_def,Prod.mk_add_mk,add_zero,zero_add] using H

theorem indicator (h : Strong p f v) {S : Set Plane} (hS : MeasurableSet S) :
    Strong p (fun i => S.indicator (f i)) (S.indicator v) := by
  classical
  apply h.field (fun x a => if x∈S then a else 0) zero_le_one (by simp)
  · intro x a b
    by_cases hx : x∈S <;> simp [hx]
  · intro g hg
    exact hg.indicator hS

theorem weight [NormedSpace ℝ V] (h : Strong p f v) (hp : 1≤p)
    {a : ℕ → Plane → ℝ} {b : Plane→ℝ} (ha : ∀ i, AEStronglyMeasurable (a i) volume)
    (hb : AEStronglyMeasurable b volume) {C : ℝ} (hC : 0≤C) (hB : ∀ i x, ‖a i x‖ ≤ C)
    (hB' : ∀ x, ‖b x‖ ≤ C) (ht : ∀ᵐ x, Tendsto (fun i => a i x) atTop (𝓝 (b x))) :
    Strong p (fun i => a i • f i) (b • v) := by
  have hm {c : Plane→ℝ} {g : Plane→V} (hc : AEStronglyMeasurable c volume) (hg : MemLp g (ENNReal.ofReal p) volume)
      (hbound : ∀ x, ‖c x‖≤C) : MemLp (c • g) (ENNReal.ofReal p) volume :=
    hg.of_le_mul (hc.smul hg.1) (.of_forall fun x => by
      change ‖c x • g x‖ ≤ C*‖g x‖
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))
  have rem := small_scalar (zero_lt_one.trans_le hp) (fun i x => a i x-b x) (fun i => (ha i).sub hb)
    (fun i x => (norm_sub_le _ _).trans (add_le_add (hB i x) (hB' x)))
    (ht.mono fun x hx => by simpa only [sub_self] using hx.sub_const (b x)) v h.mem
  refine ⟨fun i => hm (ha i) (h.seq_mem i) (hB i),hm hb h.mem hB',?_⟩
  apply squeeze_zero (fun _ => lpNorm_nonneg) (g := fun i =>
    C*lpNorm (f i-v) (ENNReal.ofReal p) volume + lpNorm ((a i-b) • v) (ENNReal.ofReal p) volume)
  · intro i
    have hleft := hm (ha i) ((h.seq_mem i).sub h.mem) (hB i)
    rw [show a i • f i - b • v = a i • (f i-v)+(a i-b) • v by rw [smul_sub,sub_smul]; abel]
    refine (lpNorm_add_le hleft (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add ?_ le_rfl)
    exact norm_control hC ((h.seq_mem i).sub h.mem) hleft.1 (.of_forall fun x => by
      change ‖a i x • (f i x-v x)‖ ≤ C*‖f i x-v x‖
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hB i x) (norm_nonneg _))
  · change Tendsto (fun i => C*lpNorm (f i-v) (ENNReal.ofReal p) volume +
      lpNorm (fun x => (a i x-b x) • v x) (ENNReal.ofReal p) volume) atTop (𝓝 0)
    simpa only [mul_zero,add_zero] using (h.lim.const_mul C).add rem

end Strong

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function MeasureTheory Topology

open scoped ENNReal ContDiff

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.ShapeVariation

private lemma linear_multiplier_memLp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℝ≥0∞} {A : Plane → E →L[ℝ] F} (hA : Continuous A)
    {C : ℝ} (hC : ∀ x y, ‖A x y‖ ≤ C*‖y‖) {f : Plane → E} (hf : MemLp f q volume) :
    MemLp (fun x => A x (f x)) q volume := by
  have hc : Continuous (fun z : E × (E →L[ℝ] F) => z.2 z.1) := continuous_snd.clm_apply continuous_fst
  exact hf.of_le_mul (hc.comp_aestronglyMeasurable (hf.1.prodMk hA.aestronglyMeasurable)) (ae_of_all _ fun x => hC x _)

private lemma linear_multiplier_limit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℝ≥0∞} {A : Plane → E →L[ℝ] F} (hA : Continuous A)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, ‖A x y‖ ≤ C*‖y‖)
    {f : ℕ → Plane → E} {v : Plane → E} (hf : ∀ i, MemLp (f i) q volume) (hv : MemLp v q volume)
    (ht : Tendsto (fun i => lpNorm (f i-v) q volume) atTop (𝓝 0)) :
    Tendsto (fun i => lpNorm ((fun x => A x (f i x)) - fun x => A x (v x)) q volume) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => lpNorm_nonneg) (g := fun i => C*lpNorm (f i-v) q volume)
  · intro i
    have hb : ∀ᵐ x : Plane, ‖A x (f i x) - A x (v x)‖ ≤ C*‖f i x-v x‖ := ae_of_all _ fun x => by
      rw [← map_sub]; exact hC _ _
    have hx := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hf i).sub hv).eLpNorm_ne_top)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := (fun x => A x (f i x)) - fun x => A x (v x))
        (g := f i-v) hb q)
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC0,toReal_eLpNorm ((hf i).sub hv).1,
      toReal_eLpNorm ((linear_multiplier_memLp hA hC (hf i)).sub (linear_multiplier_memLp hA hC hv)).1] at hx
    exact hx
  · simpa only [mul_zero] using ht.const_mul C

theorem ZeroTraceTrial.mul_smooth_into {K L : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hsη : HasCompactSupport η)
    (hsL : tsupport η ∩ interior K ⊆ interior L) :
    ZeroTraceTrial L p (fun x => η x*u x) (fun x => η x • G x + u x • fderiv ℝ η x) := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp
  obtain ⟨hu,hG,f,hf,hfu,hfG⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have hm i : MemLp (f i) q volume := (hf i).1.continuous.memLp_of_hasCompactSupport (hc i)
  have hDm i : MemLp (fderiv ℝ (f i)) q volume := ((hf i).1.continuous_fderiv (by simp)
    ).memLp_of_hasCompactSupport ((hc i).fderiv ℝ)
  obtain ⟨B,hB⟩ := hsη.exists_bound_of_continuous hη.continuous
  obtain ⟨D,hD⟩ := (hsη.fderiv ℝ).exists_bound_of_continuous (hη.continuous_fderiv (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let A (x : Plane) := η x • ContinuousLinearMap.id ℝ ℝ
  let T (x : Plane) := η x • ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)
  let S (x : Plane) := (ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ η x)
  have hA : Continuous A := hη.continuous.smul continuous_const
  have hT : Continuous T := hη.continuous.smul continuous_const
  have hS : Continuous S := ((ContinuousLinearMap.smulRightL ℝ ℝ (Plane →L[ℝ] ℝ)) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp (hη.continuous_fderiv (by simp))
  have hAb x y : ‖A x y‖ ≤ B*‖y‖ := by
    simpa [A,norm_smul] using mul_le_mul_of_nonneg_right (hB x) (norm_nonneg y)
  have hTb x y : ‖T x y‖ ≤ B*‖y‖ := by
    simpa [T,norm_smul] using mul_le_mul_of_nonneg_right (hB x) (norm_nonneg y)
  have hSb x (y : ℝ) : ‖S x y‖ ≤ D*‖y‖ := by
    simpa only [S,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,norm_smul,mul_comm D] using
      mul_le_mul_of_nonneg_left (hD x) (norm_nonneg y)
  have hV := linear_multiplier_memLp hA hAb hu
  have hG₁ := linear_multiplier_memLp hT hTb hG
  have hG₂ := linear_multiplier_memLp hS hSb hu
  have hd i x : fderiv ℝ (fun y => η y*f i y) x = T x (fderiv ℝ (f i) x) + S x (f i x) :=
    ((hη.differentiable (by simp) x).hasFDerivAt.mul ((hf i).1.differentiable (by simp) x).hasFDerivAt).fderiv
  refine ⟨hV,hG₁.add hG₂,fun i x => η x*f i x,fun i => ⟨hη.mul (hf i).1,?_⟩,
    linear_multiplier_limit hA hB0 hAb hm hu hfu,?_⟩
  · exact (subset_inter tsupport_mul_subset_left (tsupport_mul_subset_right.trans (hf i).2)).trans hsL
  · have h1 := linear_multiplier_limit hT hB0 hTb hDm hG hfG
    have h2 := linear_multiplier_limit hS hD0 hSb hm hu hfu
    apply squeeze_zero (fun _ => lpNorm_nonneg) _ (by simpa only [add_zero] using h1.add h2)
    intro i
    have eqn : fderiv ℝ (fun y => η y*f i y) - (fun x => η x • G x+u x • fderiv ℝ η x) =
        ((fun x => T x (fderiv ℝ (f i) x)) - fun x => T x (G x)) +
        ((fun x => S x (f i x)) - fun x => S x (u x)) := by
      funext x
      simp only [Pi.add_apply,Pi.sub_apply,hd]
      change _ + _ - (T x (G x) + S x (u x)) = _
      abel
    rw [eqn]
    exact lpNorm_add_le ((linear_multiplier_memLp hT hTb (hDm i)).sub hG₁) hq

theorem ZeroTraceTrial.mul_smooth {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hsη : HasCompactSupport η) :
    ZeroTraceTrial K p (fun x => η x*u x) (fun x => η x • G x + u x • fderiv ℝ η x) :=
  hz.mul_smooth_into hK hp hη hsη inter_subset_right

lemma ZeroTraceTrial.of_smooth {K : Set Plane} (hK : IsCompact K) (p : ℝ) {η : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ interior K) :
    ZeroTraceTrial K p η (fderiv ℝ η) := by
  have hc : HasCompactSupport η := hK.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)
  exact ⟨hη.continuous.memLp_of_hasCompactSupport hc,
    (hη.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ), fun _ => η,
    fun _ => ⟨hη,hs⟩, by simp, by simp⟩

theorem ZeroTraceTrial.localized_comp {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {C : NNReal} (hB : ∀ t, ‖deriv F t‖ ≤ C)
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ interior K) :
    ZeroTraceTrial K p (fun x => η x*F (u x))
      (fun x => (η x*deriv F (u x)) • G x + F (u x) • fderiv ℝ η x) := by
  let F₀ (t : ℝ) := F t-F 0
  have hd (x : ℝ) : deriv F₀ x = deriv F x := ((hF.differentiable (by simp) x).hasDerivAt.sub_const (F 0)).deriv
  have hh := hz.smooth_comp hK hp (F := F₀) (hF.sub contDiff_const) (sub_self _)
    (C := C) (fun t => hd t ▸ hB t)
  have hc : HasCompactSupport η := hK.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)
  have h := (hh.mul_smooth hK hp hη hc).add_smul hK hp (ZeroTraceTrial.of_smooth hK p hη hs) (F 0)
  convert h using 1
  · funext x
    change η x * F (u x) = η x * (F (u x)-F 0) + F 0 * η x
    ring
  · funext x
    change _ = η x • (deriv F₀ (u x) • G x) + (F (u x)-F 0) • fderiv ℝ η x + F 0 • fderiv ℝ η x
    rw [hd,smul_smul,sub_smul]
    abel

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.Polarization

open BlaschkeLebesgue.ComparisonCells

namespace BlaschkeLebesgue.MixedBoundaryTests

noncomputable def reflectedG (e : Plane ≃ᵃⁱ[ℝ] Plane) (G : Plane → Plane →L[ℝ] ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  (G (e x)).comp e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap

theorem strong_reflectedG {e : Plane ≃ᵃⁱ[ℝ] Plane} {p : ℝ} {G : ℕ → Plane → Plane →L[ℝ] ℝ}
    {H : Plane → Plane →L[ℝ] ℝ} (h : Strong p G H) : Strong p (fun i => reflectedG e (G i)) (reflectedG e H) :=
  (h.rigid e).comp ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem prod_rule (J : ℝ×ℝ→ℝ) (hJ : Differentiable ℝ J) (a b : Plane→ℝ)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (x : Plane) :
    fderiv ℝ (fun x => J (a x,b x)) x = (fderiv ℝ J (a x,b x) (1,0)) • fderiv ℝ a x +
      (fderiv ℝ J (a x,b x) (0,1)) • fderiv ℝ b x := by
  let A := fderiv ℝ J (a x,b x)
  have h := ((hJ _).hasFDerivAt.comp x ((ha x).hasFDerivAt.prodMk (hb x).hasFDerivAt)).fderiv
  ext y
  rw [show fderiv ℝ (fun z => J (a z,b z)) x = A.comp ((fderiv ℝ a x).prod (fderiv ℝ b x)) from h]
  change A (fderiv ℝ a x y,fderiv ℝ b x y)=A (1,0)*fderiv ℝ a x y + A (0,1)*fderiv ℝ b x y
  have he (s t : ℝ) : (s,t)=s • (1,0) + t • (0,1) := by ext <;> simp
  rw [he (fderiv ℝ a x y) (fderiv ℝ b x y),map_add,map_smul,map_smul]
  simp only [smul_eq_mul]; ring

namespace Cell

variable {K : Set Plane} (D : Cell K)

noncomputable def testGradient (i : Fin 2) (J : ℝ×ℝ→ℝ) (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ)
    (x : Plane) : Plane →L[ℝ] ℝ :=
  if D.X i x < D.X (1-i) x then (fderiv ℝ J (u x,u (D.E x)) (1,0)) • G x +
      (fderiv ℝ J (u x,u (D.E x)) (0,1)) • reflectedG D.E G x else 0

theorem halfTest_deriv (i : Fin 2) (J : ℝ×ℝ→ℝ) (hJ : ContDiff ℝ ∞ J)
    {δ : ℝ} (hδ : 0<δ) (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) {f : Plane→ℝ} (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (D.halfTest i J f) = D.testGradient i J f (fderiv ℝ f) := by
  funext x
  have hc := (D.smooth_X i).continuous
  have hd := (D.smooth_X (1-i)).continuous
  rcases lt_trichotomy (D.X i x) (D.X (1-i) x) with h | h | h
  · have he : D.halfTest i J f =ᶠ[𝓝 x] fun z => J (f z,f (D.E z)) := by
      filter_upwards [hc.continuousAt.eventually_lt hd.continuousAt h] with y hy using if_pos hy
    rw [he.fderiv_eq,testGradient,if_pos h]
    refine (prod_rule J (hJ.differentiable (by simp)) f (f ∘ D.E)
      (hf.differentiable (by simp)) ((hf.comp D.E.toAffineIsometry.toContinuousAffineMap.contDiff).differentiable (by simp)) x).trans ?_
    have hh : fderiv ℝ (f ∘ D.E) x=reflectedG D.E (fderiv ℝ f) x :=
      ((hf.differentiable (by simp) _).hasFDerivAt.comp x D.E.toAffineIsometry.toContinuousAffineMap.hasFDerivAt).fderiv
    rw [hh]; rfl
  · have hx : D.E x=x := by
      apply coeff_equal_fixed D.independent D.fixed_q
      fin_cases i
      · exact h
      · exact h.symm
    have hf' : Continuous (fun y => |f (D.E y)-f y|) := ((hf.continuous.comp D.E.continuous).sub hf.continuous).abs
    have he : D.halfTest i J f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hf'.continuousAt.eventually_lt_const (show |f (D.E x)-f x|<δ by simpa [hx] using hδ)] with y hy
      unfold halfTest
      split_ifs
      · exact hflat _ _ hy.le
      · rfl
    rw [he.fderiv_eq,testGradient,if_neg (not_lt.mpr h.ge)]
    exact (hasFDerivAt_const (0:ℝ) x).fderiv
  · have he : D.halfTest i J f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hd.continuousAt.eventually_lt hc.continuousAt h] with y hy using if_neg hy.not_gt
    rw [he.fderiv_eq,testGradient,if_neg h.not_gt]
    exact (hasFDerivAt_const (0:ℝ) x).fderiv

theorem halfTest_strong (i : Fin 2) {p : ℝ} (hp : 1≤p) {f : ℕ→Plane→ℝ}
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (h : Strong p f u) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hg : Strong p (fun j => fderiv ℝ (f j)) G) {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J)
    (hcJ : HasCompactSupport J) {δ : ℝ} (hδ : 0<δ) (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) :
    ∃ σ : ℕ→ℕ, StrictMono σ ∧
      Strong p (fun j => D.halfTest i J (f (σ j))) (D.halfTest i J u) ∧
      Strong p (fun j => fderiv ℝ (D.halfTest i J (f (σ j)))) (D.testGradient i J u G) := by
  let z (j : ℕ) (x : Plane) := (f j x,f j (D.E x))
  let w (x : Plane) := (u x,u (D.E x))
  have H : Strong p z w := h.pair (h.rigid D.E) hp
  obtain ⟨σ,hσ,hz⟩ := BlaschkeLebesgue.SymmetricMinimizers.exists_ae_subseq (zero_lt_one.trans_le hp) H.seq_mem H.mem H.lim
  let S := {x | D.X i x < D.X (1-i) x}
  have hS : MeasurableSet S := measurableSet_lt (D.smooth_X i).continuous.measurable (D.smooth_X (1-i)).continuous.measurable
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcJ hJ (by simp)
  have h0 : J 0=0 := hflat 0 0 (by simpa using hδ.le)
  have ht := (((H.subseq hσ).lipschitz hL h0).indicator hS)
  refine ⟨σ,hσ,ht,?_⟩
  have hW {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {P : ℕ→Plane→V} {Q : Plane→V} (hP : Strong p P Q) (a : ℝ×ℝ) :
      Strong p (fun j x => fderiv ℝ J (z (σ j) x) a • P (σ j) x)
        (fun x => fderiv ℝ J (w x) a • Q x) := by
    let A (z : ℝ×ℝ) := fderiv ℝ J z a
    have hA : Continuous A := (hJ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨C,hC⟩ := (hcJ.fderiv_apply ℝ a).exists_bound_of_continuous hA
    exact (hP.subseq hσ).weight hp (fun j => hA.comp_aestronglyMeasurable (H.seq_mem _).1)
      (hA.comp_aestronglyMeasurable H.mem.1) ((norm_nonneg _).trans (hC 0))
      (fun j x => hC _) (fun x => hC _) (hz.mono fun x hx => (hA.tendsto _).comp hx)
  have h1 := hW hg (1,0)
  have h2 := hW (strong_reflectedG (e := D.E) hg) (0,1)
  simp only [D.halfTest_deriv i J hJ hδ hflat (hf _)]
  exact (h1.add h2 hp).indicator hS

end Cell

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function MeasureTheory Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.MixedBoundaryTests

private theorem Strong.congr {V : Type} [NormedAddCommGroup V] {p : ℝ} {f g : ℕ→Plane→V} {v w : Plane→V}
    (h : Strong p f v) (he : ∀ i, f i =ᵐ[volume] g i) (h0 : v =ᵐ[volume] w) : Strong p g w := by
  refine ⟨fun i => (memLp_congr_ae (he i)).mp (h.seq_mem i),(memLp_congr_ae h0).mp h.mem,h.lim.congr fun i => ?_⟩
  rw [←toReal_eLpNorm ((h.seq_mem i).sub h.mem).1,
    ←toReal_eLpNorm (((memLp_congr_ae (he i)).mp (h.seq_mem i)).sub ((memLp_congr_ae h0).mp h.mem)).1,eLpNorm_congr_ae ((he i).sub h0)]

private theorem Strong.piece {V : Type} [NormedAddCommGroup V] {p : ℝ} (hp : 1≤p) {f g : ℕ→Plane→V}
    {v w : Plane→V} (h : Strong p f v) (k : Strong p g w) {S : Set Plane} [DecidablePred (·∈S)] (hS : MeasurableSet S) :
    Strong p (fun i x => if x∈S then f i x else g i x) (fun x => if x∈S then v x else w x) := by
  classical
  apply ((h.indicator hS).add (k.indicator hS.compl) hp).congr
  · intro i
    filter_upwards with x
    by_cases hx : x∈S <;> simp [hx]
  · filter_upwards with x
    by_cases hx : x∈S <;> simp [hx]

private theorem Strong.fixed_scalar {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ}
    {f : ℕ→Plane→V} {v : Plane→V} (h : Strong p f v) (hp : 1≤p) {a : Plane→ℝ}
    (ha : Continuous a) {C : ℝ} (hC : ∀ x, ‖a x‖≤C) :
    Strong p (fun i => a • f i) (a • v) :=
  h.weight hp (fun _ => ha.aestronglyMeasurable) ha.aestronglyMeasurable
    ((norm_nonneg _).trans (hC 0)) (fun _ => hC) hC (.of_forall fun _ => tendsto_const_nhds)

private theorem Strong.smul_fixed {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ}
    {f : ℕ→Plane→ℝ} {v : Plane→ℝ} (h : Strong p f v) {A : Plane→V}
    (ha : Continuous A) {C : ℝ} (hC : ∀ x, ‖A x‖≤C) :
    Strong p (fun i => f i • A) (v • A) :=
  h.field (fun x t => t • A x) ((norm_nonneg _).trans (hC 0)) (by simp) (fun x a b => by
      rw [←sub_smul,norm_smul,mul_comm C]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
    (fun _ hg => hg.smul ha.aestronglyMeasurable)

private theorem strong_data {K : Set Plane} (hK : IsCompact K) {p : ℝ} {u : Plane→ℝ}
    {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G) :
    ∃ f : ℕ→Plane→ℝ, (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧ tsupport (f i) ⊆ interior K) ∧
      Strong p f u ∧ Strong p (fun i => fderiv ℝ (f i)) G := by
  obtain ⟨hm,hg,f,hf,hu,hG⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  exact ⟨f,fun i => ⟨(hf i).1,hc i,(hf i).2⟩,
    ⟨fun i => (hf i).1.continuous.memLp_of_hasCompactSupport (hc i),hm,hu⟩,
    ⟨fun i => ((hf i).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc i).fderiv ℝ),hg,hG⟩⟩

namespace Cell

variable {K : Set Plane} (D : Cell K)

theorem weak_signed_test (hK : IsCompact K) {p : ℝ} (hp : 1≤p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) (hcJ : HasCompactSupport J)
    {δ : ℝ} (hδ : 0<δ) (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) {χ : ℝ→ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ t≤0, χ t=0) (hb : ∃ C : ℝ, ∀ x, ‖χ (D.X 0 x)‖≤C)
    (hd : ∃ C : ℝ, ∀ x, ‖fderiv ℝ (χ ∘ D.X 0) x‖≤C) :
    let w := χ ∘ D.X 0
    ZeroTraceTrial K p (fun x => w x*D.halfTest 0 J u x)
      (fun x => w x • D.testGradient 0 J u G x+D.halfTest 0 J u x • fderiv ℝ w x) := by
  let w := χ ∘ D.X 0
  have hw : ContDiff ℝ ∞ w := hχ.comp (D.smooth_X 0)
  obtain ⟨f,hf,h,hg⟩ := strong_data hK hz
  obtain ⟨σ,_,hv,hG⟩ := D.halfTest_strong 0 hp h (fun i => (hf i).1) hg hJ hcJ hδ hflat
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hd
  let t (i : ℕ) := D.halfTest 0 J (f (σ i))
  have hs i := D.signed_test hJ hδ hflat (hf (σ i)).1 (hf _).2.1 (hf _).2.2 hχ hχ0
  have ht i : ContDiff ℝ ∞ (t i) := D.halfTest_smooth _ hJ hδ hflat (hf _).1
  have h1 := hv.fixed_scalar hp hw.continuous hB
  have h2 := (hG.fixed_scalar hp hw.continuous hB).add
    (hv.smul_fixed (hw.continuous_fderiv (by simp)) hC) hp
  have der (i) : fderiv ℝ (fun x => w x*t i x) = w • fderiv ℝ (t i)+t i • fderiv ℝ w := by
    funext x
    exact ((hw.differentiable (by simp) x).hasFDerivAt.mul ((ht i).differentiable (by simp) x).hasFDerivAt).fderiv
  refine ⟨h1.mem,h2.mem,fun i x => w x*t i x,fun i => hs i,h1.lim,?_⟩
  simp only [der]
  exact h2.lim

theorem weak_even_test (hK : IsCompact K) {p : ℝ} (hp : 1≤p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) (hcJ : HasCompactSupport J)
    {δ : ℝ} (hδ : 0<δ) (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0)
    {n : Plane} (hn : ‖n‖=1) (hsym : MapsTo (mirror n 0) K K) (hside : ∀ x, 0≤⟪n,x⟫ → 0≤D.X 1 x) :
    let H := D.testGradient 1 J u G
    ZeroTraceTrial K p (D.halfTest 1 J u ∘ evenFold n)
      (fun x => if ⟪n,x⟫<0 then reflectedG (mirror n 0) H x else H x) := by
  classical
  let E := mirror n 0
  let S := {x : Plane | ⟪n,x⟫<0}
  have hS : MeasurableSet S := (mirror_halves hn 0).1
  obtain ⟨f,hf,h,hg⟩ := strong_data hK hz
  obtain ⟨σ,_,hv,hG⟩ := D.halfTest_strong 1 hp h (fun i => (hf i).1) hg hJ hcJ hδ hflat
  let t (i : ℕ) := D.halfTest 1 J (f (σ i))
  have hs i := D.even_test hJ hδ hflat (hf (σ i)).1 (hf _).2.1 (hf _).2.2 hn hsym hside (zero_lt_one.trans_le hp)
  have eqn (a : Plane→ℝ) (x : Plane) : (if x∈S then (a ∘ E) x else a x) = (a ∘ evenFold n) x := by
    by_cases hx : x∈S
    · exact (if_pos hx).trans (by simp only [comp_apply,evenFold_neg hn (le_of_lt hx),E])
    · exact (if_neg hx).trans (by simp only [comp_apply,evenFold_pos (le_of_not_gt hx)])
  have h1 := ((hv.rigid E).piece hp hv hS).congr (fun _ => .of_forall (eqn _)) (.of_forall (eqn _))
  have h2 := (strong_reflectedG (e := E) hG).piece hp hG hS
  have eqD i : (fun x => if x∈S then reflectedG E (fderiv ℝ (t i)) x else fderiv ℝ (t i) x) =ᵐ[volume]
      fderiv ℝ (t i ∘ evenFold n) := (even_gradient hn ((D.halfTest_smooth 1 hJ hδ hflat (hf (σ i)).1).differentiable (by simp))).mono (fun _ h => h.symm)
  have h2' := h2.congr eqD Filter.EventuallyEq.rfl
  exact zeroTrace_of_limit hK hp (fun i => hs i) h1.mem h2'.mem h1.lim h2'.lim

end Cell

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.MixedBoundaryTests

noncomputable def swapNormal (u : Fin 3→Plane) (j k : Fin 3) : Plane := (Real.sqrt 3)⁻¹ • (u j-u k)

theorem swapNormal_unit {u : Fin 3→Plane} (hu : IsEquilateralFrame u) {j k : Fin 3} (hjk : j≠k) :
    ‖swapNormal u j k‖=1 := by
  rw [swapNormal,norm_smul_of_nonneg (by positivity),←dist_eq_norm,hu.2 _ _ hjk,inv_mul_cancel₀ (by positivity)]

theorem swapNormal_symmetry {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (r : ℝ) (j k : Fin 3) :
    MapsTo (mirror (swapNormal u j k) 0) (circularHexagon r u) (circularHexagon r u) := by
  let L := (ℝ ∙ (u j-u k))ᗮ.reflection
  have hE (x : Plane) : mirror (swapNormal u j k) 0 x=L x := by
    simp only [mirror,swapNormal,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (by positivity : Real.sqrt 3≠0)))]
    change L x+(2*(0:ℝ)) • _=L x
    simp
  have hA : L (u j)=u k := Submodule.reflection_sub (by rw [hu.1,hu.1])
  have hB : L (u k)=u j := by rw [←hA]; exact Submodule.reflection_reflection _ _
  have hperm (i : Fin 3) : L (u i)=u (Equiv.swap j k i) := by
    by_cases hi : i=j
    · simpa [hi] using hA
    by_cases hi' : i=k
    · simpa [hi'] using hB
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,frame_inner hu hi,frame_inner hu hi',sub_self]
  rintro x ⟨i,l,hil,hx⟩
  rw [hE]
  refine ⟨Equiv.swap j k i,Equiv.swap j k l,(Equiv.swap j k).injective.ne hil,?_⟩
  have h := mem_image_of_mem L hx
  rwa [image_radialFan,map_smul,map_smul,hperm,hperm] at h

theorem actual_cell_normals {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) :
    let D := actualCell hlo hhi hu i
    ∃ n m : Plane, ‖n‖=1 ∧ ‖m‖=1 ∧
      MapsTo (mirror n 0) (circularHexagon r u) (circularHexagon r u) ∧
      MapsTo (mirror m 0) (circularHexagon r u) (circularHexagon r u) ∧
      (∀ x, 0≤⟪n,x⟫ ↔ 0≤D.X 1 x) ∧ (∀ x, 0<⟪n,x⟫ ↔ 0<D.X 1 x) ∧
      (∀ x∈chordCone D.q D.a D.b ∩ ball D.c 1, 0≤⟪n,x⟫ ∧ 0≤⟪m,x⟫) ∧
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        (InnerProductSpace.toDual ℝ Plane).symm (coeff D.independent 0) = s • n+t • m := by
  let D := actualCell hlo hhi hu i
  let j := i.val.1
  let l := i.val.2
  have hjl : j≠l := i.property
  obtain ⟨k,hjk,hlk⟩ : ∃ k : Fin 3, j≠k ∧ l≠k := by
    exact (by decide : ∀ j l : Fin 3, ∃ k : Fin 3, j≠k ∧ l≠k) j l
  let n := swapNormal u k l
  let m := swapNormal u j k
  let e := u j
  let f := -u l
  let R := 1-r
  let ξ := (1-2*r)/(2-3*r)
  let T := (3/2:ℝ)/(Real.sqrt 3)
  have hT : 0<T := by dsimp [T]; positivity
  have hr := minRadius_pos.trans_le hlo
  have hR : 0<R := by dsimp [R]; linarith
  have hden : 0<2-3*r := by linarith
  have hξ : 0≤ξ := div_nonneg (by linarith) hden.le
  have hξR : ξ<R := by dsimp [ξ,R]; rw [div_lt_iff₀ hden]; nlinarith [sq_nonneg (r-1/2)]
  have he : ‖e‖=1 := hu.1 _
  have hf : ‖f‖=1 := by simp [f,hu.1]
  have hne : ⟪n,e⟫=0 := by simp only [n,e,swapNormal,real_inner_smul_left,inner_sub_left,
    frame_inner hu hjk.symm,frame_inner hu hjl.symm,sub_self,mul_zero]
  have hnf : ⟪n,f⟫=T := by
    simp only [n,f,swapNormal,real_inner_smul_left,inner_neg_right,inner_sub_left,
      frame_inner hu hlk.symm,real_inner_self_eq_norm_sq,hu.1,T]; ring
  have hme : ⟪m,e⟫=T := by
    simp only [m,e,swapNormal,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,
      hu.1,frame_inner hu hjk.symm,T]; ring
  have hmf : ⟪m,f⟫=0 := by simp only [m,f,swapNormal,real_inner_smul_left,inner_neg_right,
    inner_sub_left,frame_inner hu hjl,frame_inner hu hlk.symm,sub_self,neg_zero,mul_zero]
  have hq : D.q=ξ • e := rfl
  have hA : D.a-D.q=(R-ξ) • e := (sub_smul _ _ _).symm
  have hB : D.b-D.q=r • f-ξ • e := by simp [D,actualCell,ξ,e,f,j,l,axisPoint]
  have hnx (x : Plane) : ⟪n,x⟫ = (D.X 1 x)*(r*T) := by
    have hx := congrArg (fun z => ⟪n,z⟫) (coord_expansion D.independent x)
    change ⟪n,x-D.q⟫=⟪n,D.X 0 x • (D.a-D.q)+D.X 1 x • (D.b-D.q)⟫ at hx
    rw [hA,hB] at hx
    simpa only [hq,inner_sub_right,inner_add_right,real_inner_smul_right,hne,hnf,mul_zero,
      sub_zero,zero_add] using hx
  refine ⟨n,m,swapNormal_unit hu hlk.symm,swapNormal_unit hu hjk,swapNormal_symmetry hu _ _ _,
    swapNormal_symmetry hu _ _ _,fun x => by rw [hnx,mul_nonneg_iff_of_pos_right (mul_pos hr hT)],
    fun x => by rw [hnx,mul_pos_iff_of_pos_right (mul_pos hr hT)],?_,?_⟩
  · intro x hx
    obtain ⟨s,t,hs,ht,h⟩ := chordCone_wedge hlo hhi hu i hx
    have heq : x=s • (R • e)+t • (r • f) := by simpa only [R,e,f,j,l,smul_neg,neg_smul] using h
    rw [heq]
    simp only [inner_add_right,real_inner_smul_right,hne,hnf,hme,hmf,mul_zero,zero_add,add_zero]
    exact ⟨by positivity,by positivity⟩
  · let B := (R-ξ)*r*T
    have hBpos : 0<B := mul_pos (mul_pos (sub_pos.mpr hξR) hr) hT
    refine ⟨ξ/B,r/B,div_nonneg hξ hBpos.le,div_nonneg hr.le hBpos.le,?_⟩
    apply (InnerProductSpace.toDual ℝ Plane).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext x
    have hv := coord_vector D.independent
    let v0 := coeff D.independent 0 x
    let v1 := coeff D.independent 1 x
    have hex : x=v0 • (D.a-D.q)+v1 • (D.b-D.q) := by
      simpa only [add_sub_cancel_right] using coord_expansion D.independent (x+D.q)
    rw [hex,map_add,map_smul,map_smul,hv.1,hv.2.1,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,add_zero]
    change v0=⟪(ξ/B) • n+(r/B) • m,v0 • (D.a-D.q)+v1 • (D.b-D.q)⟫
    rw [hA,hB]
    simp only [inner_add_left,inner_add_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hne,hnf,hme,hmf,
      mul_zero,sub_zero,zero_add,zero_sub]
    field_simp [B,(sub_pos.mpr hξR).ne',hr.ne',hT.ne']
    ring

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.DirectionalOrder

theorem ordered_translates {u : Plane → ℝ} (hu : Measurable u) {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ s : ℝ, 0 < s → ∀ᵐ x, ⟪n,x⟫ < s → u (mirror n s x) ≤ u x) :
    ∀ᵐ h : ℝ, 0 < h → ∀ᵐ x : Plane, 0 < ⟪n,x⟫ → u (x+(2*h) • n) ≤ u x := by
  let Q (s : ℝ) (x : Plane) := 0 < s → ⟪n,x⟫ < s → u (x+(2*(s-⟪n,x⟫)) • n) ≤ u x
  have hQ (s : ℝ) : ∀ᵐ x, Q s x := by
    by_cases hs : 0 < s
    · filter_upwards [hord s hs] with x hx
      intro _ h
      simpa only [mirror_apply hn] using hx h
    · exact ae_of_all _ fun _ h => (hs h).elim
  have hmeas : MeasurableSet {z : ℝ × Plane | Q z.1 z.2} := by
    dsimp [Q]
    measurability
  have hx : ∀ᵐ x : Plane, ∀ᵐ s : ℝ, Q s x :=
    (Measure.ae_ae_comm hmeas).1 (ae_of_all _ hQ)
  let P (x : Plane) (h : ℝ) := 0 < h → 0 < ⟪n,x⟫ → u (x+(2*h) • n) ≤ u x
  have hP : ∀ᵐ x : Plane, ∀ᵐ h : ℝ, P x h := by
    filter_upwards [hx] with x hx
    have ht := (measurePreserving_add_right (volume : Measure ℝ) ⟪n,x⟫).quasiMeasurePreserving.tendsto_ae.eventually hx
    filter_upwards [ht] with h hh
    intro hp hx0
    have hq := hh (by linarith : 0 < h+⟪n,x⟫) (by linarith : ⟪n,x⟫ < h+⟪n,x⟫)
    simpa only [add_sub_cancel_right] using hq
  have hMP : MeasurableSet {z : Plane × ℝ | P z.1 z.2} := by
    dsimp [P]
    measurability
  filter_upwards [(Measure.ae_ae_comm hMP).1 hP] with h hh
  exact fun hpos => hh.mono fun x hx => hx hpos

theorem exists_ordered_shifts {u : Plane → ℝ} (hu : Measurable u) {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ s : ℝ, 0 < s → ∀ᵐ x, ⟪n,x⟫ < s → u (mirror n s x) ≤ u x) :
    ∃ t : ℕ → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ i, ∀ᵐ x : Plane, 0 < ⟪n,x⟫ → u (x+t i • n) ≤ u x := by
  let b (i : ℕ) := 1/((i:ℝ)+1)
  have hbpos (i : ℕ) : 0 < b i := by dsimp [b]; positivity
  have hsel (i : ℕ) := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := (volume : Measure ℝ)) (s := Ioo 0 (b i / 2))
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith [hbpos i]))
    (ae_restrict_of_ae (ordered_translates hu hn hord))
  choose h hi hgood using hsel
  refine ⟨fun i => 2*h i,fun i => ?_, ?_,fun i => hgood i (hi i).1⟩
  · refine ⟨mul_pos (by norm_num) (hi i).1,?_⟩
    have hb : b i ≤ 1 := (div_le_one (by positivity : 0 < (i:ℝ)+1)).2 (by linarith [Nat.cast_nonneg (α := ℝ) i])
    linarith [(hi i).2]
  · apply squeeze_zero (fun i => mul_nonneg (by norm_num) (hi i).1.le)
      (fun i => show 2*h i ≤ b i by linarith [(hi i).2])
    exact tendsto_one_div_add_atTop_nhds_zero_nat

end BlaschkeLebesgue.DirectionalOrder

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.DirectionalOrder

theorem weak_test_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] ℝ →L[ℝ] ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : ℕ → Plane → E} {v : Plane → E} (hf : ∀ n, MemLp (f n) q volume) (hv : MemLp v q volume)
    (ht : Tendsto (fun n => lpNorm (f n-v) q volume) atTop (𝓝 0))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ x, B (f n x) (ψ x)) atTop (𝓝 (∫ x, B (v x) (ψ x))) := by
  let r := ENNReal.conjExponent q
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q⟩
  have hψm : MemLp ψ r volume := hψ.memLp_of_hasCompactSupport hs
  have hl : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hv.toLp v)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simpa only [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm ((hf _).sub hv).1] using ht
  let A : Lp E q (volume : Measure Plane) →L[ℝ] Lp ℝ r volume →L[ℝ] ℝ := B.lpPairing volume q r
  have h := ((A.flip (hψm.toLp ψ)).continuous.tendsto _).comp hl
  change Tendsto (fun i => A ((hf i).toLp (f i)) (hψm.toLp ψ)) atTop (𝓝 (A (hv.toLp v) (hψm.toLp ψ))) at h
  have he {g : Plane → E} (hgm : MemLp g q volume) :
      A (hgm.toLp g) (hψm.toLp ψ) = ∫ x, B (g x) (ψ x) := by
    rw [show A = B.lpPairing volume q r from rfl,B.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hgm.coeFn_toLp,hψm.coeFn_toLp] with x hx hx' using by rw [hx,hx']
  simpa only [he] using h

theorem weak_integration_by_parts {p : ℝ} (hp : 1 ≤ p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) (n : Plane) :
    (∫ x, ψ x * (G x n)) = -(∫ x, fderiv ℝ ψ x n * u x) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  obtain ⟨hu,hG,f,hf,htu,htG⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have hfm i : MemLp (f i) (ENNReal.ofReal p) volume := (hf i).1.continuous.memLp_of_hasCompactSupport (hc i)
  have hDm i : MemLp (fderiv ℝ (f i)) (ENNReal.ofReal p) volume :=
    ((hf i).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc i).fderiv ℝ)
  let B := (ContinuousLinearMap.mul ℝ ℝ).comp (ContinuousLinearMap.apply ℝ ℝ n)
  have h1 := weak_test_limit B hDm hG htG hψ.continuous hψs
  have hψd : Continuous (fun x => fderiv ℝ ψ x n) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 := weak_test_limit (ContinuousLinearMap.mul ℝ ℝ) hfm hu htu hψd (hψs.fderiv_apply ℝ n)
  have he (i : ℕ) : (∫ x, ψ x * fderiv ℝ (f i) x n) = -(∫ x, fderiv ℝ ψ x n * f i x) := by
    let f' := fun x => fderiv ℝ (f i) x n
    have hf' : Continuous f' := ((hf i).1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := n) (f := ψ) (g := f i)
      ((hψd.mul (hf i).1.continuous).integrable_of_hasCompactSupport ((hψs.fderiv_apply ℝ n).mul_right))
      ((hψ.continuous.mul hf').integrable_of_hasCompactSupport hψs.mul_right)
      ((hψ.continuous.mul (hf i).1.continuous).integrable_of_hasCompactSupport hψs.mul_right)
      (fun x _ => hψ.differentiable (by simp) x) (fun x _ => (hf i).1.differentiable (by simp) x)
  change Tendsto (fun i => ∫ x, fderiv ℝ (f i) x n * ψ x) atTop (𝓝 (∫ x, G x n * ψ x)) at h1
  change Tendsto (fun i => ∫ x, f i x * fderiv ℝ ψ x n) atTop (𝓝 (∫ x, u x * fderiv ℝ ψ x n)) at h2
  simp_rw [mul_comm _ (ψ _)] at h1
  simp_rw [mul_comm _ (fderiv ℝ ψ _ n)] at h2
  exact tendsto_nhds_unique (h1.congr he) h2.neg

end BlaschkeLebesgue.DirectionalOrder

end

section

open scoped RealInnerProductSpace

namespace BlaschkeLebesgue

private lemma scalar_picone {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    0 ≤ x ^ p + (p - 1) - p * x ∧ (x ^ p + (p - 1) - p * x = 0 ↔ x = 1) := by
  by_cases heq : x = 1
  · subst x
    simp
  · have hs : x - 1 ≠ 0 := sub_ne_zero.mpr heq
    have h := one_add_mul_self_lt_rpow_one_add (s := x - 1) (by linarith) hs hp
    rw [show 1 + (x - 1) = x by ring] at h
    have hpos : 0 < x ^ p + (p - 1) - p * x := by linarith
    exact ⟨hpos.le, iff_of_false hpos.ne' heq⟩

theorem picone_remainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p t : ℝ} (hp : 1 < p) (ht : 0 < t) (a b : E) :
    let r := ‖a‖ ^ p + (p - 1) * t ^ p * ‖b‖ ^ p -
      p * t ^ (p - 1) * ‖b‖ ^ (p - 2) * ⟪b, a⟫
    0 ≤ r ∧ (r = 0 ↔ a = t • b) := by
  dsimp only
  have hp' : 0 < p := zero_lt_one.trans hp
  by_cases hb0 : b = 0
  · subst b
    simp [Real.zero_rpow hp'.ne', Real.rpow_nonneg (norm_nonneg a),
      Real.rpow_eq_zero (norm_nonneg a) hp'.ne']
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  let s := t * ‖b‖
  let x := ‖a‖ / s
  let k := p * t ^ (p - 1) * ‖b‖ ^ (p - 2)
  have hs : 0 < s := mul_pos ht hb
  have hx : 0 ≤ x := div_nonneg (norm_nonneg a) hs.le
  have hk : 0 < k := mul_pos (mul_pos hp' (Real.rpow_pos_of_pos ht _))
    (Real.rpow_pos_of_pos hb _)
  have hsp : 0 < s ^ p := Real.rpow_pos_of_pos hs _
  have hproduct : s ^ p * x ^ p = ‖a‖ ^ p := by
    dsimp [x]
    rw [Real.div_rpow (norm_nonneg a) hs.le, mul_div_cancel₀ _ hsp.ne']
  have hscale : s ^ p = t ^ p * ‖b‖ ^ p := Real.mul_rpow ht.le hb.le
  have hlinear : s ^ p * p * x = k * (‖b‖ * ‖a‖) := by
    rw [hscale]
    dsimp [x, s, k]
    rw [Real.rpow_sub ht, Real.rpow_sub hb, Real.rpow_one, Real.rpow_two]
    field_simp [ht.ne', hb.ne']
  have hdecomp : ‖a‖ ^ p + (p - 1) * t ^ p * ‖b‖ ^ p - k * ⟪b, a⟫ =
      s ^ p * (x ^ p + (p - 1) - p * x) + k * (‖b‖ * ‖a‖ - ⟪b, a⟫) := by
    linear_combination -hproduct - (p - 1) * hscale + hlinear
  rw [hdecomp]
  obtain ⟨hscalar, heq⟩ := scalar_picone hp hx
  have hcs := sub_nonneg.mpr (real_inner_le_norm b a)
  have hfirst := mul_nonneg hsp.le hscalar
  have hsecond := mul_nonneg hk.le hcs
  refine ⟨add_nonneg hfirst hsecond, ?_⟩
  constructor
  · intro hz
    have hfirst0 : s ^ p * (x ^ p + (p - 1) - p * x) = 0 := by linarith
    have hsecond0 : k * (‖b‖ * ‖a‖ - ⟪b, a⟫) = 0 := by linarith
    have hx1 := heq.mp ((mul_eq_zero.mp hfirst0).resolve_left hsp.ne')
    have hn : ‖a‖ = t * ‖b‖ := (div_eq_one_iff_eq hs.ne').mp hx1
    have hi : ⟪b, a⟫ = ‖b‖ * ‖a‖ :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hsecond0).resolve_left hk.ne')).symm
    have hsq := norm_sub_sq_real a (t • b)
    rw [real_inner_smul_right, ← real_inner_comm a b, hi, norm_smul, Real.norm_of_nonneg ht.le,
      hn] at hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a - t • b)]))
  · intro hab
    have hn : ‖a‖ = s := by rw [hab, norm_smul, Real.norm_of_nonneg ht.le]
    have hx1 : x = 1 := (div_eq_one_iff_eq hs.ne').mpr hn
    have hi : ⟪b, a⟫ = ‖b‖ * ‖a‖ := by
      rw [hab, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg ht.le]
      ring
    rw [heq.mpr hx1, hi]
    ring

end BlaschkeLebesgue

end

section

open Filter Function Set

open scoped ContDiff Topology

open BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.LogRegularization

noncomputable def floorShift (ε t : ℝ) : ℝ :=
  ε + clip (ε/4) (t+ε/2) - clip (ε/4) (ε/2)

theorem floorShift_smooth (ε : ℝ) : ContDiff ℝ ∞ (floorShift ε) :=
  (contDiff_const.add ((smooth_clip _).comp (contDiff_id.add contDiff_const))).sub contDiff_const

theorem floorShift_bound {ε : ℝ} (hε : 0 < ε) (t : ℝ) : ε/2 ≤ floorShift ε t := by
  have ha := (clip_bounds (by positivity : 0 < ε/4) (t+ε/2)).1
  have hb := (clip_bounds (by positivity : 0 < ε/4) (ε/2)).2.1
  rw [max_eq_right (by positivity : 0 ≤ ε/2)] at hb
  dsimp [floorShift]
  linarith

theorem floorShift_deriv (ε t : ℝ) : HasDerivAt (floorShift ε) (rise (ε/4) (t+ε/2)) t := by
  have h := (clip_deriv (ε/4) (t+ε/2)).comp t ((hasDerivAt_id t).add_const (ε/2))
  change HasDerivAt (fun x => ε+clip (ε/4) (x+ε/2)-clip (ε/4) (ε/2)) _ t
  simpa only [Function.comp_def,id_eq,mul_one] using (h.const_add ε).sub_const (clip (ε/4) (ε/2))

theorem floorShift_deriv_nonnegative {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (floorShift ε) 1 t := by
  have h := floorShift_deriv ε t
  rw [rise,Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0 < ε/4)).2 (by linarith))] at h
  exact h

theorem floorShift_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : floorShift ε t = t+ε := by
  have h : (∫ x in (0:ℝ)..t, (1:ℝ)) = floorShift ε t - floorShift ε 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => floorShift_deriv_nonnegative hε
      (by rw [uIcc_of_le ht] at hx; exact hx.1)) (continuous_const.intervalIntegrable ..)
  simpa [floorShift] using (show floorShift ε t = t+ε by
    have h₀ : floorShift ε 0 = ε := by simp [floorShift]
    rw [h₀] at h
    simp at h
    linarith)

noncomputable def reciprocal (p ε t : ℝ) : ℝ := floorShift ε t ^ (1-p)

theorem reciprocal_smooth {ε : ℝ} (hε : 0 < ε) (p : ℝ) : ContDiff ℝ ∞ (reciprocal p ε) :=
  (floorShift_smooth ε).rpow_const_of_ne fun t => (lt_of_lt_of_le (half_pos hε) (floorShift_bound hε t)).ne'

theorem reciprocal_deriv {ε : ℝ} (hε : 0 < ε) (p t : ℝ) :
    deriv (reciprocal p ε) t = rise (ε/4) (t+ε/2) * (1-p) * floorShift ε t ^ (-p) := by
  have hpos := lt_of_lt_of_le (half_pos hε) (floorShift_bound hε t)
  have h := ((floorShift_deriv ε t).rpow_const (p := 1-p) (Or.inl hpos.ne')).deriv
  change deriv (fun y => floorShift ε y ^ (1-p)) t = _
  simpa [show 1-p-1 = -p by ring,mul_comm,mul_left_comm,mul_assoc] using h

theorem reciprocal_deriv_bound {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (t : ℝ) :
    ‖deriv (reciprocal p ε) t‖ ≤ (p-1)*(ε/2)^(-p) := by
  rw [reciprocal_deriv hε,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ rise (ε/4) (t+ε/2) from Real.smoothTransition.nonneg _),abs_of_nonpos (by linarith : 1-p ≤ 0),
    abs_of_nonneg (Real.rpow_nonneg ((half_pos hε).le.trans (floorShift_bound hε t)) _)]
  have h1 : rise (ε/4) (t+ε/2) ≤ 1 := Real.smoothTransition.le_one _
  have h2 := Real.rpow_le_rpow_of_nonpos (half_pos hε) (floorShift_bound hε t) (by linarith : -p ≤ 0)
  apply mul_le_mul _ h2 (Real.rpow_nonneg ((half_pos hε).le.trans (floorShift_bound hε t)) _) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hp.le)]

theorem reciprocal_formula {p ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    reciprocal p ε t = (t+ε)^(1-p) ∧ deriv (reciprocal p ε) t = (1-p)*(t+ε)^(-p) := by
  refine ⟨by rw [reciprocal,floorShift_eq hε ht],?_⟩
  rw [reciprocal_deriv hε,floorShift_eq hε ht,rise,Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (by positivity : 0 < ε/4)).2 (by linarith)),one_mul]

noncomputable def logShift (ε t : ℝ) : ℝ := Real.log (floorShift ε t) - Real.log ε

theorem logShift_smooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (logShift ε) :=
  ((floorShift_smooth ε).log (fun t => (lt_of_lt_of_le (half_pos hε) (floorShift_bound hε t)).ne')).sub contDiff_const

theorem logShift_zero {ε : ℝ} (hε : 0 < ε) : logShift ε 0 = 0 := by simp [logShift,floorShift_eq hε le_rfl]

theorem logShift_deriv {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    deriv (logShift ε) t = rise (ε/4) (t+ε/2) / floorShift ε t := by
  exact (((floorShift_deriv ε t).log (lt_of_lt_of_le (half_pos hε) (floorShift_bound hε t)).ne').sub_const _).deriv

theorem logShift_deriv_bound {ε : ℝ} (hε : 0 < ε) (t : ℝ) : ‖deriv (logShift ε) t‖ ≤ 1/(ε/2) := by
  rw [logShift_deriv hε,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (show 0 ≤ rise (ε/4) (t+ε/2) from Real.smoothTransition.nonneg _)
    ((half_pos hε).le.trans (floorShift_bound hε t)))]
  exact div_le_div₀ zero_le_one (Real.smoothTransition.le_one _) (half_pos hε) (floorShift_bound hε t)

theorem logShift_formula {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    logShift ε t = Real.log (t+ε) - Real.log ε ∧ deriv (logShift ε) t = 1/(t+ε) := by
  refine ⟨by rw [logShift,floorShift_eq hε ht],?_⟩
  rw [logShift_deriv hε,floorShift_eq hε ht,rise,Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (by positivity : 0 < ε/4)).2 (by linarith))]

end BlaschkeLebesgue.LogRegularization

end

section

open Set Filter Function MeasureTheory Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.MixedBoundaryTests

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.LogRegularization

namespace BlaschkeLebesgue.LogEstimate

lemma flux_self {p : ℝ} (hp : 1 < p) (G : Plane →L[ℝ] ℝ) : flux p G G = ‖G‖^p := by
  rw [flux,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
  by_cases h : ‖G‖ = 0
  · simp [h, Real.zero_rpow (zero_lt_one.trans hp).ne']
  rw [← Real.rpow_two,← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
  congr 1
  ring

lemma flux_bound {p : ℝ} (hp : 1 < p) (G H : Plane →L[ℝ] ℝ) :
    |flux p G H| ≤ ‖G‖^(p-1)*‖H‖ := by
  by_cases h : G=0
  · simp [flux,h, Real.zero_rpow (sub_pos.mpr hp).ne']
  have hpos := norm_pos_iff.mpr h
  rw [flux,abs_mul,abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  calc
    _ ≤ ‖G‖^(p-2)*(‖G‖*‖H‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hpos.le _)
      simpa only [LinearIsometryEquiv.norm_map] using abs_real_inner_le_norm
        ((InnerProductSpace.toDual ℝ Plane).symm G) ((InnerProductSpace.toDual ℝ Plane).symm H)
    _ = _ := by
      rw [← mul_assoc,← Real.rpow_add_one hpos.ne']
      ring_nf

theorem integrable_flux {p : ℝ} (hp : 1 < p) {G H : Plane → Plane →L[ℝ] ℝ}
    (hG : MemLp G (ENNReal.ofReal p) volume) (hH : MemLp H (ENNReal.ofReal p) volume)
    (hmG : Measurable G) (hmH : Measurable H) : Integrable (fun x => flux p (G x) (H x)) := by
  let W := fun x => ‖G x‖+‖H x‖
  have hi : Integrable (fun x => W x^p) := by
    have h := (hG.norm.add hH.norm).integrable_norm_rpow (by simp [zero_lt_one.trans hp]) ENNReal.ofReal_ne_top
    simpa only [W,Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.toReal_ofReal (zero_lt_one.trans hp).le] using h
  apply hi.mono' (by
    apply Measurable.aestronglyMeasurable
    unfold flux
    fun_prop)
  filter_upwards with x
  refine (flux_bound hp _ _).trans ?_
  by_cases hz : W x = 0
  · have hg : ‖G x‖ = 0 := by dsimp [W] at hz; linarith [norm_nonneg (H x),norm_nonneg (G x)]
    simp [hz,hg,Real.zero_rpow (sub_pos.mpr hp).ne',Real.zero_rpow (zero_lt_one.trans hp).ne']
  have hW : 0 ≤ W x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ W x^(p-1)*W x := mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
      (sub_nonneg.mpr hp.le)) (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) (Real.rpow_nonneg hW _)
    _ = _ := by rw [← Real.rpow_add_one hz]; congr 1; ring

private lemma absorb {p C A : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    C*A^(p-1) ≤ ((p-1)/2)*A^p + C*(2*C/(p-1))^(p-1) := by
  let T := 2*C/(p-1)
  have hT : 0 ≤ T := div_nonneg (by positivity) (sub_pos.mpr hp).le
  rcases le_total A T with h|h
  · have hl := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA h (sub_nonneg.mpr hp.le)) hC
    have hX := Real.rpow_nonneg hA p
    calc
      _ ≤ C*T^(p-1) := hl
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by linarith) hX)
  · have hscale : C ≤ ((p-1)/2)*A := by
      have hh := (div_le_iff₀ (sub_pos.mpr hp)).1 h
      linarith
    have hAp : A^(p-1)*A = A^p := by
      rcases hA.eq_or_lt with ha|ha
      · simp [←ha,Real.zero_rpow (zero_lt_one.trans hp).ne']
      · rw [← Real.rpow_add_one ha.ne']; congr 1; ring
    have hl := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hA (p-1))
    have hb : 0 ≤ C*T^(p-1) := mul_nonneg hC (Real.rpow_nonneg hT _)
    calc
      _ ≤ ((p-1)/2)*(A^(p-1)*A) := by linarith only [hl,mul_right_comm ((p-1)/2) A (A^(p-1)),mul_assoc ((p-1)/2) (A^(p-1)) A]
      _ ≤ _ := by rw [hAp]; exact le_add_of_nonneg_right hb

private lemma test_flux_bound {p b η C : ℝ} (hp : 1 < p) (hb : 0 < b) (hη : 0 ≤ η)
    (hC : 0 ≤ C) (G Z : Plane →L[ℝ] ℝ) (hZ : ‖Z‖ ≤ C*η^((p-1)/p)) :
    flux p G ((η*((1-p)*b^(-p))) • G+b^(1-p) • Z) ≤
      -((p-1)/2)*(η*(‖G‖/b)^p) + C*(2*C/(p-1))^(p-1) := by
  have hp0 := zero_lt_one.trans hp
  let A := η^(1/p)*(‖G‖/b)
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hη _) (div_nonneg (norm_nonneg _) hb.le)
  have hAp : A^p = η*(‖G‖/b)^p := by
    rw [show A = _ from rfl,Real.mul_rpow (Real.rpow_nonneg hη _) (div_nonneg (norm_nonneg _) hb.le),
      ← Real.rpow_mul hη, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hAp' : A^(p-1) = η^((p-1)/p)*(‖G‖/b)^(p-1) := by
    rw [show A = _ from rfl,Real.mul_rpow (Real.rpow_nonneg hη _) (div_nonneg (norm_nonneg _) hb.le),
      ← Real.rpow_mul hη]
    ring_nf
  have h1 : b^(-p)*‖G‖^p = (‖G‖/b)^p := by
    rw [Real.div_rpow (norm_nonneg _) hb.le, Real.rpow_neg hb.le, div_eq_mul_inv, mul_comm]
  have h2 : b^(1-p)*‖G‖^(p-1) = (‖G‖/b)^(p-1) := by
    rw [show 1-p = -(p-1) by ring,Real.rpow_neg hb.le,Real.div_rpow (norm_nonneg _) hb.le,
      div_eq_mul_inv,mul_comm]
  have hcross : b^(1-p)*flux p G Z ≤ C*A^(p-1) := by
    calc
      _ ≤ b^(1-p)*(‖G‖^(p-1)*‖Z‖) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (flux_bound hp _ _)) (Real.rpow_nonneg hb.le _)
      _ = (‖G‖/b)^(p-1)*‖Z‖ := by rw [← mul_assoc,h2]
      _ ≤ (‖G‖/b)^(p-1)*(C*η^((p-1)/p)) :=
        mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hb.le) _)
      _ = _ := by rw [hAp']; ring
  rw [flux_add_smul,flux_self hp]
  have hmain : η*((1-p)*b^(-p))*‖G‖^p = -(p-1)*(η*(‖G‖/b)^p) := by rw [← h1]; ring
  rw [hmain]
  have hbound := absorb hp hC hA
  rw [hAp] at hbound
  linarith

theorem log_caccioppoli {p : ℝ} (hp : 1 < p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x)
    (hlambda : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p))
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hsη : tsupport η ⊆ interior K)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hDη : ∀ x, ‖fderiv ℝ η x‖ ≤ C*(η x)^((p-1)/p)) :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → (∫ x, η x*(‖G x‖/(u x+ε))^p) ≤ B := by
  have hp0 := zero_lt_one.trans hp
  let T := C*(2*C/(p-1))^(p-1)
  let compact := tsupport η
  have hcompact : IsCompact compact := hK.of_isClosed_subset (isClosed_tsupport _) (hsη.trans interior_subset)
  let W := compact.indicator fun _ => T
  have hW : Integrable W := (integrable_indicator_iff hcompact.measurableSet).2
    (integrableOn_const hcompact.measure_lt_top.ne)
  refine ⟨(∫ x, W x)/((p-1)/2),?_⟩
  intro ε hε
  let F := reciprocal p ε
  have hF : ContDiff ℝ ∞ F := reciprocal_smooth hε p
  have hFb := reciprocal_deriv_bound hp hε
  let C₀ : ℝ≥0 := ⟨(p-1)*(ε/2)^(-p),mul_nonneg (sub_nonneg.mpr hp.le) (Real.rpow_nonneg (half_pos hε).le _)⟩
  have hZ := hz.localized_comp hK hp.le hF (C := C₀) hFb hη hsη
  let v := fun x => η x*F (u x)
  let H := fun x => (η x*deriv F (u x)) • G x + F (u x) • fderiv ℝ η x
  have hv : Measurable v := hη.continuous.measurable.mul (hF.continuous.measurable.comp hu)
  have hHm : Measurable H := ((hη.continuous.measurable.mul ((hF.continuous_deriv (by simp)).measurable.comp hu)).smul hG).add
    ((hF.continuous.measurable.comp hu).smul (hη.continuous_fderiv (by simp)).measurable)
  have hw := ground_state_weak_equation hK hp hz hZ hu hv hG hHm he
  have hnon : 0 ≤ ∫ x, flux p (G x) (H x) := by
    rw [show (∫ x, flux p (G x) (H x)) = _ from hw]
    apply mul_nonneg hlambda (integral_nonneg_of_ae _)
    filter_upwards [hnn] with x hx
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg hx (mul_nonneg (hη0 _)
      (Real.rpow_nonneg (lt_of_lt_of_le (half_pos hε) (floorShift_bound hε _)).le _)))
  let E := fun x => η x*(‖G x‖/(u x+ε))^p
  have hηm := hη.continuous.measurable
  have hEI : Integrable E := by
    have hgI := energy_integrable hp0 hz.2.1
    apply (hgI.const_mul (ε^(-p))).mono' (by apply Measurable.aestronglyMeasurable; dsimp [E]; fun_prop)
    filter_upwards [hnn] with x hx
    have hpos : 0 < u x+ε := by linarith
    change ‖η x*(‖G x‖/(u x+ε))^p‖ ≤ ε^(-p)*‖G x‖^p
    rw [Real.norm_of_nonneg (mul_nonneg (hη0 x) (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hpos.le) _)),
      Real.div_rpow (norm_nonneg _) hpos.le,div_eq_mul_inv,← Real.rpow_neg hpos.le]
    have hεb := Real.rpow_le_rpow_of_nonpos hε (le_add_of_nonneg_left hx) (by linarith : -p ≤ 0)
    calc
      _ ≤ ‖G x‖^p*(u x+ε)^(-p) := mul_le_of_le_one_left (by positivity) (hη1 _)
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hεb (Real.rpow_nonneg (norm_nonneg _) _)
  have hle : (∫ x, flux p (G x) (H x)) ≤ ∫ x, -((p-1)/2)*E x + W x := by
    apply integral_mono_ae (integrable_flux hp hz.2.1 hZ.2.1 hG hHm) ((hEI.const_mul _).add hW)
    filter_upwards [hnn] with x hx
    have hband := reciprocal_formula (p := p) hε hx
    by_cases hxS : x ∈ compact
    · change flux p (G x) (((η x*deriv (reciprocal p ε) (u x)) • G x)+reciprocal p ε (u x) • fderiv ℝ η x) ≤ _
      rw [hband.1,hband.2]
      simpa only [E,W,indicator_of_mem hxS,T,Pi.add_apply] using
        test_flux_bound hp (add_pos_of_nonneg_of_pos hx hε) (hη0 x) hC (G x) (fderiv ℝ η x) (hDη x)
    · have hηx := image_eq_zero_of_notMem_tsupport hxS
      have hdηx := fderiv_of_notMem_tsupport ℝ hxS
      simp [W,E,hxS, hηx,hdηx,flux]
  rw [integral_add (hEI.const_mul _) hW,integral_const_mul] at hle
  apply (le_div_iff₀ (by linarith : 0 < (p-1)/2)).2
  change (∫ x, E x)*((p-1)/2) ≤ _
  linarith

end BlaschkeLebesgue.LogEstimate

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.ShapeVariation

theorem ZeroTraceTrial.vanishes {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 0 < p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) :
    ∀ᵐ x, x ∉ interior K → u x = 0 ∧ G x = 0 := by
  obtain ⟨hm,hG,f,hf,hu,hg⟩ := hz
  have hcp (n : ℕ) : HasCompactSupport (f n) := hK.of_isClosed_subset (isClosed_tsupport _)
    ((hf n).2.trans interior_subset)
  have hfm (n : ℕ) : MemLp (f n) (ENNReal.ofReal p) volume :=
    (hf n).1.continuous.memLp_of_hasCompactSupport (hcp n)
  have hgm (n : ℕ) : MemLp (fderiv ℝ (f n)) (ENNReal.ofReal p) volume :=
    ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hcp n).fderiv ℝ)
  obtain ⟨σ,_,hσ⟩ := SymmetricMinimizers.exists_ae_subseq hp hfm hm hu
  obtain ⟨τ,_,hτ⟩ := SymmetricMinimizers.exists_ae_subseq hp hgm hG hg
  filter_upwards [hσ,hτ] with x hx hGx
  intro hout
  have hv (n : ℕ) : f n x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hout ((hf n).2 h))
  have hd (n : ℕ) : fderiv ℝ (f n) x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hout ((hf n).2 (tsupport_fderiv_subset ℝ h)))
  exact ⟨tendsto_nhds_unique hx (by simpa only [hv] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))),
    tendsto_nhds_unique hGx (by simpa only [hd] using (tendsto_const_nhds (x := (0 : Plane →L[ℝ] ℝ)) (f := atTop (α := ℕ))))⟩

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.Polarization

open BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

def region (i : Fin 2) : Set Plane :=
  {x | 0<D.X i x ∧ D.X i x<D.X (1-i) x} ∩ ball D.c 1

theorem open_region (i : Fin 2) : IsOpen (D.region i) :=
  ((isOpen_lt continuous_const (D.smooth_X i).continuous).inter
    (isOpen_lt (D.smooth_X i).continuous (D.smooth_X (1-i)).continuous)).inter isOpen_ball

theorem region_interior (i : Fin 2) : D.region i ⊆ interior K := by
  intro x hx
  apply D.cone_inside ⟨?_,hx.2⟩
  have hs := hx.1
  fin_cases i
  · exact ⟨_,_,hs.1.le,hs.1.le.trans hs.2.le,coord_expansion D.independent x⟩
  · exact ⟨_,_,hs.1.le.trans hs.2.le,hs.1.le,coord_expansion D.independent x⟩

theorem disk_reflected (x : Plane) : D.E x∈ball D.c 1 ↔ x∈ball D.c 1 := by
  simp only [mem_ball]
  conv_lhs => rw [←D.fixed_c,D.E.dist_map]

theorem reflected_region (i : Fin 2) (x : Plane) : D.E x∈D.region (1-i) ↔ x∈D.region i := by
  have hc := coeff_reflection D.independent D.fixed_q x
  change D.X 0 (D.E x)=D.X 1 x ∧ D.X 1 (D.E x)=D.X 0 x at hc
  fin_cases i <;> change (_ ∧ _) ∧ D.E x∈ball D.c 1 ↔ (_ ∧ _) ∧ x∈ball D.c 1
  · change (0<D.X 1 (D.E x) ∧ D.X 1 (D.E x)<D.X 0 (D.E x)) ∧ _ ↔ _
    rw [hc.1,hc.2,D.disk_reflected]
    rfl
  · change (0<D.X 0 (D.E x) ∧ D.X 0 (D.E x)<D.X 1 (D.E x)) ∧ _ ↔ _
    rw [hc.1,hc.2,D.disk_reflected]
    rfl

theorem fields_outside {p : ℝ} (hp : 0<p) (hK : IsCompact K) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) :
    ∀ᵐ x, x∉ball D.c 1 → u x=0 ∧ G x=0 ∧ u (D.E x)=0 ∧ G (D.E x)=0 := by
  have h := hz.vanishes hK hp
  filter_upwards [h,(rigid_measurePreserving D.E).quasiMeasurePreserving.tendsto_ae.eventually h] with x hx hy
  intro hxo
  have hp1 := hx (fun hi => hxo (D.body_inside hi))
  have hp2 := hy (fun hi => hxo ((D.disk_reflected x).mp (D.body_inside hi)))
  exact ⟨hp1.1,hp1.2,hp2⟩

theorem test_measurable (i : Fin 2) {u : Plane→ℝ} (hu : Measurable u) {J : ℝ×ℝ→ℝ} (hJ : Continuous J) :
    Measurable (D.halfTest i J u) :=
  Measurable.ite (measurableSet_lt (D.smooth_X i).continuous.measurable (D.smooth_X _).continuous.measurable)
    (hJ.measurable.comp (hu.prodMk (hu.comp D.E.continuous.measurable))) measurable_const

theorem gradient_measurable (i : Fin 2) {u : Plane→ℝ} (hu : Measurable u) {G : Plane→Plane→L[ℝ]ℝ}
    (hG : Measurable G) {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) : Measurable (D.testGradient i J u G) := by
  have hW (a : ℝ×ℝ) : Measurable (fun x => fderiv ℝ J (u x,u (D.E x)) a) :=
    ((hJ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
      (hu.prodMk (hu.comp D.E.continuous.measurable))
  have hR : Measurable (reflectedG D.E G) :=
    ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip D.E.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable.comp
      (hG.comp D.E.continuous.measurable)
  exact Measurable.ite (measurableSet_lt (D.smooth_X i).continuous.measurable (D.smooth_X _).continuous.measurable)
    (((hW (1,0)).smul hG).add ((hW (0,1)).smul hR)) measurable_const

theorem test_outside {p : ℝ} (hp : 0<p) (hK : IsCompact K) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (i : Fin 2) {J : ℝ×ℝ→ℝ} (hJ : J (0,0)=0) :
    ∀ᵐ x, x∉ball D.c 1 → D.halfTest i J u x=0 ∧ D.testGradient i J u G x=0 := by
  filter_upwards [D.fields_outside hp hK hz] with x hx
  intro ho
  obtain ⟨h1,h2,h3,h4⟩ := hx ho
  simp [halfTest,testGradient,reflectedG,h1,h2,h3,h4,hJ]

theorem test_mem {K : Set Plane} (D : Cell K) (hK : IsCompact K) {p : ℝ} (hp : 1≤p)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G) (i : Fin 2)
    {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) (hcJ : HasCompactSupport J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) :
    MemLp (D.halfTest i J u) (ENNReal.ofReal p) volume ∧ MemLp (D.testGradient i J u G) (ENNReal.ofReal p) volume := by
  obtain ⟨hm,hG,f,hf,h1,h2⟩ := hz
  have hc n : HasCompactSupport (f n) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf n).2.trans interior_subset)
  obtain ⟨_,_,hval,hgrad⟩ := D.halfTest_strong i hp
    ⟨fun n => (hf n).1.continuous.memLp_of_hasCompactSupport (hc n),hm,h1⟩ (fun n => (hf n).1)
    ⟨fun n => ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc n).fderiv ℝ),hG,h2⟩
    hJ hcJ hδ hflat
  exact ⟨hval.mem,hgrad.mem⟩

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.LogEstimate

open BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.MixedBoundaryTests

theorem integrable_mass {p : ℝ} (hp : 1<p) {u v : Plane→ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (hv : MemLp v (ENNReal.ofReal p) volume)
    (hum : Measurable u) (hvm : Measurable v) : Integrable (fun x => mass p (u x) (v x)) := by
  let W (x : Plane) := ‖u x‖+‖v x‖
  have hi := energy_integrable (zero_lt_one.trans hp) (hu.norm.add hv.norm)
  refine hi.mono' (by apply Measurable.aestronglyMeasurable; unfold mass; fun_prop) (.of_forall fun x => ?_)
  have hW : 0≤W x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  change ‖mass p (u x) (v x)‖ ≤ ‖W x‖^p
  rw [Real.norm_of_nonneg hW]
  by_cases hu0 : u x=0
  · simp [mass,hu0,Real.rpow_nonneg hW]
  have ha := abs_pos.mpr hu0
  have hW' : 0<W x := by dsimp [W]; positivity
  rw [mass,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg ha.le _),abs_mul,←mul_assoc,
    ←Real.rpow_add_one ha.ne',show p-2+1=p-1 by ring]
  calc
    _ ≤ W x^(p-1)*W x := mul_le_mul (Real.rpow_le_rpow ha.le
      (le_add_of_nonneg_right (norm_nonneg (v x))) (sub_nonneg.mpr hp.le))
      (le_add_of_nonneg_left (norm_nonneg (u x))) (abs_nonneg _) (Real.rpow_nonneg hW _)
    _ = _ := by rw [←Real.rpow_add_one hW'.ne']; congr 1; ring

private theorem zeroTrace_congr {K : Set Plane} {p : ℝ} {v w : Plane→ℝ} {G H : Plane→Plane→L[ℝ]ℝ}
    (h : ZeroTraceTrial K p v G) (hv : v=ᵐ[volume]w) (hG : G=ᵐ[volume]H) : ZeroTraceTrial K p w H := by
  obtain ⟨hm,hgm,f,hf,h1,h2⟩ := h
  have hm' := (memLp_congr_ae hv).mp hm
  have hgm' := (memLp_congr_ae hG).mp hgm
  have aux {V : Type} [NormedAddCommGroup V] {a b c : Plane→V} (hab : a=ᵐ[volume]b) :
      lpNorm (c-a) (ENNReal.ofReal p) volume=lpNorm (c-b) (ENNReal.ofReal p) volume := by
    have he := Filter.EventuallyEq.rfl (f := c) |>.sub hab
    by_cases ha : AEStronglyMeasurable (c-a) volume
    · rw [←toReal_eLpNorm ha,←toReal_eLpNorm (ha.congr he),eLpNorm_congr_ae he]
    · rw [lpNorm_of_not_aestronglyMeasurable ha,lpNorm_of_not_aestronglyMeasurable (fun h => ha (h.congr he.symm))]
  exact ⟨hm',hgm',f,hf,h1.congr (fun _ => aux hv),h2.congr (fun _ => aux hG)⟩

noncomputable def layer (j : ℕ) (t : ℝ) : ℝ := Real.smoothTransition ((j+1:ℝ)*t-1)

theorem layer_smooth (j : ℕ) : ContDiff ℝ ∞ (layer j) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem layer_zero (j : ℕ) {t : ℝ} (ht : t≤0) : layer j t=0 ∧ deriv (layer j) t=0 := by
  have h : (j+1:ℝ)*t-1 < 0 := by linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ)≤j+1 by positivity) ht]
  have hc : Continuous (fun t : ℝ => (j+1:ℝ)*t-1) := by fun_prop
  have he : layer j =ᶠ[𝓝 t] fun _ => 0 := (hc.continuousAt.eventually_lt_const h).mono
    fun _ hx => Real.smoothTransition.zero_of_nonpos hx.le
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (deriv_const ..)⟩

theorem layer_rising (j : ℕ) (t : ℝ) : 0≤deriv (layer j) t := by
  apply Monotone.deriv_nonneg
  intro a b hab
  exact Real.smoothTransition.monotone (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hab (show (0:ℝ)≤j+1 by positivity)) _)

theorem layer_limit {t : ℝ} (ht : 0<t) : Tendsto (fun j => layer j t) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/t)
  filter_upwards [h] with j hj
  symm
  apply Real.smoothTransition.one_of_one_le
  have hj' := (div_le_iff₀ ht).mp hj
  linarith

private theorem layer_deriv_bounded (j : ℕ) : ∃ C : ℝ, ∀ t, ‖deriv (layer j) t‖ ≤ C := by
  let R := (2:ℝ)/(j+1)
  have hc := (layer_smooth j).continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := R)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,fun t => ?_⟩
  rcases le_total t 0 with h | h
  · rw [(layer_zero j h).2,norm_zero]; exact le_max_right _ _
  by_cases ht : t≤R
  · exact (hC _ ⟨h,ht⟩).trans (le_max_left _ _)
  have hR : 1<(j+1:ℝ)*t-1 := by
    have := (div_lt_iff₀ (show (0:ℝ)<j+1 by positivity)).mp (lt_of_not_ge ht : R<t)
    linarith only [this,mul_comm (j+1:ℝ) t]
  have hx : Continuous (fun t : ℝ => (j+1:ℝ)*t-1) := by fun_prop
  have he : layer j=ᶠ[𝓝 t] fun _ => 1 := (hx.continuousAt.eventually_const_lt hR).mono
    fun _ hy => Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq,deriv_const,norm_zero]; exact le_max_right _ _

namespace Cell

variable {K : Set Plane} (D : Cell K)

theorem layer_derivative (j : ℕ) (x : Plane) :
    fderiv ℝ (layer j ∘ D.X 0) x=deriv (layer j) (D.X 0 x) • coeff D.independent 0 := by
  have hcoord : HasFDerivAt (D.X 0) (coeff D.independent 0) x := by
    change HasFDerivAt (fun y => coeff D.independent 0 (y-D.q)) _ x
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
      ((coeff D.independent 0).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const D.q))
  exact (((layer_smooth j).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hcoord).fderiv

theorem signed_equation (hK : IsCompact K) {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hSign : ∀ᵐ x ∂volume.restrict (D.region 0), flux p (G x) (coeff D.independent 0) ≤ 0)
    {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) (hcJ : HasCompactSupport J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) (hpos : ∀ x, 0≤J x) :
    firstEigenvalue K p*(∫ x in D.region 0, mass p (u x) (D.halfTest 0 J u x)) ≤
      ∫ x in D.region 0, flux p (G x) (D.testGradient 0 J u G x) := by
  let F := D.region 0
  let v := D.halfTest 0 J u
  let H := D.testGradient 0 J u G
  let χ (j : ℕ) := layer j ∘ D.X 0
  let N (j : ℕ) := fderiv ℝ (χ j)
  have hF := (D.open_region 0).measurableSet
  have hχ (j) : ContDiff ℝ ∞ (χ j) := (layer_smooth j).comp (D.smooth_X 0)
  have hN j x : N j x=deriv (layer j) (D.X 0 x) • coeff D.independent 0 := D.layer_derivative _ _
  have hNb j : ∃ C : ℝ, ∀ x, ‖N j x‖≤C := by
    obtain ⟨C,hC⟩ := layer_deriv_bounded j
    exact ⟨C*‖coeff D.independent 0‖,fun x => by rw [hN,norm_smul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)⟩
  have htest (j) : ZeroTraceTrial K p (F.indicator (fun x => χ j x*v x))
      (F.indicator (fun x => χ j x • H x+v x • N j x)) := by
    have h := D.weak_signed_test hK hp.le hz hJ hcJ hδ hflat (layer_smooth j)
      (fun _ ht => (layer_zero j ht).1) ⟨1,fun x => by rw [layer,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _⟩ (hNb j)
    have hout := D.test_outside (zero_lt_one.trans hp) hK hz 0 (J := J) (hflat 0 0 (by simpa using hδ.le))
    have happ : ∀ᵐ x, x∉F → χ j x*v x=0 ∧ χ j x • H x+v x • N j x=0 := by
      filter_upwards [hout] with x hx hxo
      by_cases hb : x∈ball D.c 1
      · by_cases hs : 0<D.X 0 x
        · have hh : ¬D.X 0 x<D.X (1-0) x := fun hi => hxo ⟨⟨hs,hi⟩,hb⟩
          simp only [v,H,halfTest,testGradient,if_neg hh,mul_zero,smul_zero,zero_smul,add_zero,and_self]
        · obtain ⟨h1,h2⟩ := layer_zero j (le_of_not_gt hs)
          simp [χ,h1,hN,h2]
      · obtain ⟨h1,h2⟩ := hx hb
        simp [v,H,h1,h2]
    apply zeroTrace_congr h
    · filter_upwards [happ] with x hx
      change χ j x*v x=F.indicator (fun y => χ j y*v y) x
      by_cases hxf : x∈F
      · rw [indicator_of_mem hxf]
      · rw [indicator_of_notMem hxf]; exact (hx hxf).1
    · filter_upwards [happ] with x hx
      change χ j x • H x+v x • N j x=F.indicator (fun y => χ j y • H y+v y • N j y) x
      by_cases hxf : x∈F
      · rw [indicator_of_mem hxf]
      · exact (hx hxf).2.trans (indicator_of_notMem hxf _).symm
  obtain ⟨hvm,hHm⟩ := D.test_mem hK hp.le hz 0 hJ hcJ hδ hflat
  have hvmeas : Measurable v := D.test_measurable 0 hu hJ.continuous
  have hHmeas : Measurable H := D.gradient_measurable 0 hu hg hJ
  have hNmeas j : Measurable (N j) := ((hχ j).continuous_fderiv (by simp)).measurable
  apply supersolution_of_signed_layer hK hF hp hz hu hg he hvmeas hHmeas χ N
    (fun j => (hχ j).continuous.measurable) hNmeas
    (fun _ => .of_forall fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)
    ((ae_restrict_mem hF).mono fun x hx => layer_limit hx.1.1) htest
    (integrable_flux hp hz.2.1 hHm hg hHmeas).integrableOn (integrable_mass hp hz.1 hvm hu hvmeas).integrableOn
  · intro j
    obtain ⟨C,hC⟩ := hNb j
    have hM : MemLp (fun x => v x • N j x) (ENNReal.ofReal p) volume := hvm.of_le_mul
      ((hvmeas.smul (hNmeas j)).aestronglyMeasurable) (.of_forall fun x => by
        rw [norm_smul,mul_comm C]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
    exact (integrable_flux hp hz.2.1 hM hg (hvmeas.smul (hNmeas j))).integrableOn.congr_fun
      (fun x _ => by simp [flux]; ring) hF
  · intro j
    filter_upwards [hSign,ae_restrict_mem hF] with x hx hxf
    refine ⟨by change 0≤D.halfTest 0 J u x; rw [halfTest,if_pos hxf.1.2]; exact hpos _,?_⟩
    rw [hN]
    have hh := flux_add_smul p (deriv (layer j) (D.X 0 x)) 0 (G x) (coeff D.independent 0) 0
    simp only [zero_smul,add_zero,zero_mul] at hh
    rw [hh]
    exact mul_nonpos_of_nonneg_of_nonpos (layer_rising _ _) hx

end Cell

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Function MeasureTheory Filter

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.DirectionalOrder

theorem weak_gradient_covariance {p : ℝ} (hp : 1 ≤ p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (L : Plane ≃ₗᵢ[ℝ] Plane) (hU : ∀ᵐ x, u (L x) = u x) :
    ∀ᵐ x, (G (L x)).comp L.toContinuousLinearMap = G x := by
  have hq := ENNReal.one_le_ofReal.mpr hp
  have hintegral (f : Plane → ℝ) : (∫ x, f (L x)) = ∫ x, f x :=
    L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding f
  have hdir (n : Plane) : ∀ᵐ x, (G (L x)) (L n) = G x n := by
    apply ae_eq_of_integral_contDiff_smul_eq
    · exact (((ContinuousLinearMap.apply ℝ ℝ (L n)).comp_memLp' hz.2.1).comp_measurePreserving
        L.measurePreserving).locallyIntegrable hq
    · exact ((ContinuousLinearMap.apply ℝ ℝ n).comp_memLp' hz.2.1).locallyIntegrable hq
    intro ψ hψ hs
    let χ (x : Plane) := ψ (L.symm x)
    have hχ : ContDiff ℝ 1 χ := (hψ.of_le (by simp)).comp L.symm.contDiff
    have hχc : HasCompactSupport χ := hs.comp_homeomorph L.symm.toHomeomorph
    have hd (x : Plane) : fderiv ℝ χ (L x) (L n) = fderiv ℝ ψ x n := by
      have h := ((hψ.differentiable (by simp) (L.symm (L x))).hasFDerivAt.comp (L x)
        L.symm.toContinuousLinearMap.hasFDerivAt).fderiv
      change fderiv ℝ χ (L x) = _ at h
      rw [h]
      simp
    calc
      _ = ∫ y, χ y * (G y) (L n) := by
        rw [← hintegral (fun y => χ y * (G y) (L n))]
        simp [χ,smul_eq_mul]
      _ = -(∫ y, fderiv ℝ χ y (L n) * u y) := weak_integration_by_parts hp hK hz hχ hχc (L n)
      _ = -(∫ x, fderiv ℝ ψ x n * u x) := by
        rw [← hintegral (fun y => fderiv ℝ χ y (L n) * u y)]
        congr 1
        apply integral_congr_ae
        filter_upwards [hU] with x hx using by rw [hd,hx]
      _ = _ := (weak_integration_by_parts hp hK hz (hψ.of_le (by simp)) hs n).symm
  let b := PiLp.basisFun 2 ℝ (Fin 2)
  filter_upwards [ae_all_iff.2 (fun i => hdir (b i))] with x hx
  have h := b.ext (f₁ := ((G (L x)).comp L.toContinuousLinearMap).toLinearMap)
    (f₂ := (G x).toLinearMap) hx
  exact ContinuousLinearMap.ext fun z => LinearMap.congr_fun h z

end BlaschkeLebesgue.DirectionalOrder

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.LogEstimate

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

theorem even_equation (hK : IsCompact K) {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    {n : Plane} (hn : ‖n‖=1) (hnK : MapsTo (mirror n 0) K K)
    (hside : ∀ x, 0≤⟪n,x⟫ ↔ 0≤D.X 1 x) (hside' : ∀ x, 0<⟪n,x⟫ ↔ 0<D.X 1 x)
    (husym : ∀ᵐ x, u (mirror n 0 x)=u x)
    {J : ℝ×ℝ→ℝ} (hJ : ContDiff ℝ ∞ J) (hcJ : HasCompactSupport J) {δ : ℝ} (hδ : 0<δ)
    (hflat : ∀ a b, |b-a|≤δ → J (a,b)=0) :
    (∫ x in D.region 1, flux p (G x) (D.testGradient 1 J u G x)) =
      firstEigenvalue K p*(∫ x in D.region 1, mass p (u x) (D.halfTest 1 J u x)) := by
  let R := mirror n 0
  let L := (ℝ ∙ n)ᗮ.reflection
  have hRL (x : Plane) : R x=L x := by simp [R,mirror,L]
  have hcov := BlaschkeLebesgue.DirectionalOrder.weak_gradient_covariance hp.le hK hz L
    (by simpa only [←hRL] using husym)
  let F := D.region 1
  let v := D.halfTest 1 J u
  let H := D.testGradient 1 J u G
  let w := v ∘ evenFold n
  let A (x : Plane) := if ⟪n,x⟫<0 then reflectedG R H x else H x
  have hw : ZeroTraceTrial K p w A := D.weak_even_test hK hp.le hz hJ hcJ hδ hflat hn hnK (fun x => (hside x).mp)
  have hpos {x : Plane} (hx : x∈F) : 0<⟪n,x⟫ := (hside' _).mpr hx.1.1
  have hneg {x : Plane} (hx : 0<⟪n,x⟫) : ⟪n,R x⟫<0 := by rw [show R=mirror n 0 by rfl,mirror_coordinate hn]; linarith
  have hflip {x : Plane} (hx : ⟪n,x⟫<0) : 0<⟪n,R x⟫ := by rw [show R=mirror n 0 by rfl,mirror_coordinate hn]; linarith
  have hd : Disjoint F (R '' F) := disjoint_left.mpr fun x hx ⟨y,hy,hyx⟩ =>
    (hneg (hpos hy)).not_gt (hyx.symm ▸ hpos hx)
  have hF := (D.open_region 1).measurableSet
  have hnear {x : Plane} (c : 0<⟪n,x⟫) : w x=v x ∧ A x=H x :=
    ⟨congrArg v (evenFold_pos c.le),if_neg c.not_gt⟩
  have hfar {x : Plane} (c : ⟪n,x⟫<0) : w x=v (R x) ∧ A x=reflectedG R H x :=
    ⟨congrArg v (evenFold_neg hn c.le),if_pos c⟩
  have hvm := D.test_measurable 1 hu hJ.continuous
  have hHm : Measurable H := D.gradient_measurable 1 hu hg hJ
  have hwm : Measurable w := hvm.comp (evenFold_lipschitz n).choose_spec.continuous.measurable
  have hRm : Measurable (reflectedG R H) :=
    ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip R.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable.comp
      (hHm.comp R.continuous.measurable)
  have hAm : Measurable A := Measurable.ite (mirror_halves hn 0).1 hRm hHm
  have hout := D.test_outside (zero_lt_one.trans hp) hK hz 1 (J := J) (hflat 0 0 (by simpa using hδ.le))
  have hret : ∀ᵐ x, x∉F → 0<⟪n,x⟫ → v x=0 ∧ H x=0 := by
    filter_upwards [hout] with x hx hxf hx0
    by_cases hdisk : x∈ball D.c 1
    · have hphase : ¬D.X 1 x<D.X 0 x := fun hh => hxf ⟨⟨(hside' _).mp hx0,hh⟩,hdisk⟩
      change ¬D.X 1 x<D.X (1-1) x at hphase
      simp only [v,H,halfTest,testGradient,if_neg hphase,and_self]
    · exact hx hdisk
  have hall : ∀ᵐ x, x∉F∪R '' F → w x=0 ∧ A x=0 := by
    filter_upwards [hret,(rigid_measurePreserving R).quasiMeasurePreserving.tendsto_ae.eventually hret,
      mirror_gap_conull hn 0] with x hx hy hnone hout'
    rcases lt_or_gt_of_ne hnone with h | h
    · have hRnot : R x∉F := fun hRF => hout' (Or.inr ⟨R x,hRF,mirror_involutive hn 0 x⟩)
      obtain ⟨h1,h2⟩ := hy hRnot (hflip h)
      rw [(hfar h).1,(hfar h).2,reflectedG,h1,h2]; simp
    · rw [(hnear h).1,(hnear h).2]
      exact hx (fun hF' => hout' (Or.inl hF')) h
  have hpair : ∀ᵐ x ∂volume.restrict F, u (R x)=u x ∧ w (R x)=w x ∧
      (G (R x)).comp R.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap=G x ∧
      (A (R x)).comp R.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap=A x := by
    filter_upwards [ae_restrict_mem hF,ae_restrict_of_ae husym,ae_restrict_of_ae hcov] with x hx hu' hg'
    have c := hpos hx
    refine ⟨hu',?_,?_,?_⟩
    · rw [(hfar (hneg c)).1,(hnear c).1,show R (R x)=x from mirror_involutive hn 0 x]
    · rw [hRL]; exact hg'
    · rw [(hfar (hneg c)).2,(hnear c).2,reflectedG,show R (R x)=x from mirror_involutive hn 0 x]
      ext y
      change H x (L (L y))=H x y
      rw [show L (L y)=y from Submodule.reflection_reflection _ _]
  have hh := weak_identity_of_even_extension hK R hF hd hp hz hw hu hwm hg hAm he
    (integrable_flux hp hz.2.1 hw.2.1 hg hAm) (integrable_mass hp hz.1 hw.1 hu hwm) hall hpair
  change (∫ x in F, flux p (G x) (A x))=_ at hh
  convert hh using 1
  · apply setIntegral_congr_fun hF
    exact fun _ hx => congrArg (flux p _) (hnear (hpos hx)).2.symm
  · congr 1
    apply setIntegral_congr_fun hF
    exact fun _ hx => congrArg (mass p _) (hnear (hpos hx)).1.symm

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.LogEstimate

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.MixedBoundaryTests

set_option maxHeartbeats 2000000 in
noncomputable def eps (j : ℕ) : ℝ := 1/(j+1:ℝ)

set_option maxHeartbeats 2000000 in
theorem eps_pos (j : ℕ) : 0<eps j := by dsimp [eps]; positivity

set_option maxHeartbeats 2000000 in
theorem eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

set_option maxHeartbeats 2000000 in
private theorem clip_limit (t : ℝ) : Tendsto (fun j => clip (eps j) t) atTop (𝓝 (max 0 t)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
    (fun j => (clip_bounds (eps_pos j) t).2.2) (fun j => (clip_bounds (eps_pos j) t).2.1)
  simpa only [mul_zero,sub_zero] using (eps_lim.const_mul 2).const_sub (max 0 t)

set_option maxHeartbeats 2000000 in
theorem rise_limit (t : ℝ) : ∀ᶠ j in atTop, rise (eps j) t = if 0<t then 1 else 0 := by
  by_cases ht : 0<t
  · filter_upwards [eps_lim.eventually_lt_const (half_pos ht)] with j hj
    rw [if_pos ht,rise,Real.smoothTransition.one_of_one_le ((one_le_div (eps_pos j)).mpr (by linarith))]
  · exact .of_forall fun j => by
      rw [if_neg ht,rise,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith [eps_pos j,le_of_not_gt ht]) (eps_pos j).le)]

set_option maxHeartbeats 2000000 in
theorem clip_comp_flat {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hc : HasCompactSupport P)
    (h0 : ∀ a, P (a,a)=0) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ a b : ℝ, |b-a|≤δ → (clip ε ∘ P) (a,b)=0 := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hP (by simp)
  refine ⟨ε/(C+1),by positivity,fun a b h => clip_zero hε ?_⟩
  have hh := hC.dist_le_mul (a,b) (a,a)
  rw [h0,dist_zero_right,Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg _)] at hh
  have hB := (le_div_iff₀ (show 0<(C:ℝ)+1 by positivity)).1 h
  exact (le_abs_self (P (a,b))).trans (hh.trans (by nlinarith [abs_nonneg (b-a)]))

set_option maxHeartbeats 2000000 in
private theorem flux_smul (p t : ℝ) (G H : Plane→L[ℝ]ℝ) : flux p G (t • H)=t*flux p G H := by
  simp [flux]; ring

namespace Cell

variable {K : Set Plane} (D : Cell K)

set_option maxHeartbeats 2000000 in
noncomputable def rawValue (P : ℝ×ℝ→ℝ) (u : Plane→ℝ) (x : Plane) : ℝ := P (u x,u (D.E x))

set_option maxHeartbeats 2000000 in
noncomputable def rawGradient (P : ℝ×ℝ→ℝ) (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ) (x : Plane) : Plane→L[ℝ]ℝ :=
  fderiv ℝ P (u x,u (D.E x)) (1,0) • G x + fderiv ℝ P (u x,u (D.E x)) (0,1) • reflectedG D.E G x

set_option maxHeartbeats 2000000 in
theorem raw_meas {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) {u : Plane→ℝ} (hu : Measurable u)
    {G : Plane→Plane→L[ℝ]ℝ} (hg : Measurable G) : Measurable (D.rawValue P u) ∧ Measurable (D.rawGradient P u G) := by
  have hw := hu.prodMk (hu.comp D.E.continuous.measurable)
  have hd (a : ℝ×ℝ) := ((hP.continuous_fderiv (by simp)).clm_apply (continuous_const (y := a))).measurable.comp hw
  have hR : Measurable (reflectedG D.E G) :=
    ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip D.E.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable.comp
      (hg.comp D.E.continuous.measurable)
  exact ⟨hP.continuous.measurable.comp hw,((hd (1,0)).smul hg).add ((hd (0,1)).smul hR)⟩

set_option maxHeartbeats 2000000 in
private theorem stationary {V : Type} [NormedAddCommGroup V] {p : ℝ} {g : Plane→V}
    (h : MemLp g (ENNReal.ofReal p) volume) : Strong p (fun _ => g) g :=
  ⟨fun _ => h,h,by simp⟩

set_option maxHeartbeats 2000000 in
private theorem raw_weight {p : ℝ} {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P)
    {z : Plane→ℝ×ℝ} (hz : AEStronglyMeasurable z volume) (w : ℝ×ℝ) {A : Plane→Plane→L[ℝ]ℝ}
    (hA : MemLp A (ENNReal.ofReal p) volume) :
    MemLp (fun x => fderiv ℝ P (z x) w • A x) (ENNReal.ofReal p) volume := by
  let α (v : ℝ×ℝ) := fderiv ℝ P v w
  have hw : Continuous α := (hP.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := (hcP.fderiv_apply ℝ w).exists_bound_of_continuous hw
  apply hA.of_le_mul (c := B) ((hw.comp_aestronglyMeasurable hz).smul hA.1)
  exact .of_forall fun x => by
    change ‖α (z x) • A x‖ ≤ B * ‖A x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

set_option maxHeartbeats 2000000 in
private theorem raw_pair {p : ℝ} (hp : 1≤p) {u : Plane→ℝ} (hu : MemLp u (ENNReal.ofReal p) volume) :
    MemLp (fun x => (u x,u (D.E x))) (ENNReal.ofReal p) volume := by
  let z (x : Plane) : ℝ×ℝ := (u x,u (D.E x))
  have Z : Strong p (fun _ => z) z := (stationary hu).pair ((stationary hu).rigid D.E) hp
  exact Z.mem

set_option maxHeartbeats 2000000 in
private theorem raw_lip {p : ℝ} {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P)
    (h0 : P 0=0) {z : Plane→ℝ×ℝ} (hz : MemLp z (ENNReal.ofReal p) volume) :
    MemLp (fun x => P (z x)) (ENNReal.ofReal p) volume := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcP hP (by simp)
  exact ((stationary hz).lipschitz hC h0).mem

set_option maxHeartbeats 2000000 in
private theorem ref_mem {p : ℝ} {G : Plane→Plane→L[ℝ]ℝ} (h : MemLp G (ENNReal.ofReal p) volume) :
    MemLp (reflectedG D.E G) (ENNReal.ofReal p) volume :=
  (strong_reflectedG (e := D.E) (stationary h)).mem

set_option maxHeartbeats 2000000 in
theorem raw_mem {p : ℝ} (hp : 1≤p) {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P)
    (h0 : P 0=0) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (hg : MemLp G (ENNReal.ofReal p) volume) :
    MemLp (D.rawValue P u) (ENNReal.ofReal p) volume ∧ MemLp (D.rawGradient P u G) (ENNReal.ofReal p) volume := by
  let z (x : Plane) : ℝ×ℝ := (u x,u (D.E x))
  have hZ : MemLp z (ENNReal.ofReal p) volume := D.raw_pair hp hu
  let A (x : Plane) := fderiv ℝ P (z x) (1,0) • G x
  let B (x : Plane) := fderiv ℝ P (z x) (0,1) • reflectedG D.E G x
  have h1 : MemLp A (ENNReal.ofReal p) volume := raw_weight hP hcP hZ.1 (1,0) hg
  have h2 : MemLp B (ENNReal.ofReal p) volume := raw_weight hP hcP hZ.1 (0,1) (D.ref_mem hg)
  have hv := raw_lip (p := p) (P := P) (z := z) hP hcP h0 hZ
  have hab := MemLp.add (f := A) (g := B) h1 h2
  exact ⟨hv,hab⟩

set_option maxHeartbeats 2000000 in
theorem positive_integral_limits (i : Fin 2) {p : ℝ} (hp : 1<p) {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P)
    (hcP : HasCompactSupport P) (h0 : P 0=0) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hu : Measurable u) (hg : Measurable G) (hum : MemLp u (ENNReal.ofReal p) volume)
    (hgm : MemLp G (ENNReal.ofReal p) volume) :
    let F := D.region i
    let S := {x | 0<D.rawValue P u x}
    let J := fun j => clip (eps j) ∘ P
    Tendsto (fun j => ∫ x in F, flux p (G x) (D.testGradient i (J j) u G x)) atTop
      (𝓝 (∫ x in F∩S, flux p (G x) (D.rawGradient P u G x))) ∧
    Tendsto (fun j => ∫ x in F, mass p (u x) (D.halfTest i (J j) u x)) atTop
      (𝓝 (∫ x in F∩S, mass p (u x) (D.rawValue P u x))) := by
  let F := D.region i
  let v := D.rawValue P u
  let H := D.rawGradient P u G
  let S := {x | 0<v x}
  let J (j : ℕ) := clip (eps j) ∘ P
  have hJs (j) : ContDiff ℝ ∞ (J j) := (smooth_clip _).comp hP
  have hF := (D.open_region i).measurableSet
  obtain ⟨hv,hH⟩ := D.raw_meas hP hu hg
  obtain ⟨hvm,hHm⟩ := D.raw_mem hp.le hP hcP h0 hum hgm
  have hS : MeasurableSet S := measurableSet_lt measurable_const hv
  have hfi := integrable_flux hp hgm hHm hg hH
  have hmi := integrable_mass hp hum hvm hu hv
  have hA (j) (x) (hx : x∈F) : D.testGradient i (J j) u G x=rise (eps j) (v x) • H x := by
    have hd := ((clip_deriv (eps j) (v x)).comp_hasFDerivAt (u x,u (D.E x))
      ((hP.differentiable (by simp) _).hasFDerivAt)).fderiv
    change fderiv ℝ (J j) (u x,u (D.E x))=rise (eps j) (v x) • fderiv ℝ P (u x,u (D.E x)) at hd
    simp only [testGradient,if_pos hx.1.2,hd,smul_apply,smul_eq_mul,H,rawGradient,
      smul_add,smul_smul]
  have hB (j) (x) (hx : x∈F) : D.halfTest i (J j) u x=clip (eps j) (v x) := if_pos hx.1.2
  have hEqA (j) : ∀ᵐ x ∂volume.restrict F,
      flux p (G x) (D.testGradient i (J j) u G x)=rise (eps j) (v x)*flux p (G x) (H x) :=
    (ae_restrict_mem hF).mono fun x hx => by rw [hA j x hx,flux_smul]
  have hEqB (j) : ∀ᵐ x ∂volume.restrict F, mass p (u x) (D.halfTest i (J j) u x)=
      mass p (u x) (clip (eps j) (v x)) := (ae_restrict_mem hF).mono fun x hx => by rw [hB j x hx]
  constructor
  · rw [←setIntegral_indicator hS]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖flux p (G x) (H x)‖)
      (fun j => by
        have hj := D.gradient_measurable i hu hg (hJs j)
        apply Measurable.aestronglyMeasurable
        unfold flux; fun_prop) hfi.norm.integrableOn
    · intro j
      filter_upwards [hEqA j] with x hx
      rw [hx,norm_mul,rise,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [ae_restrict_mem hF] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [rise_limit (v x)] with j hj
      rw [hA _ _ hx,flux_smul,hj]
      by_cases ht : 0<v x <;> simp [S,ht,H]
  · rw [←setIntegral_indicator hS]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖mass p (u x) (v x)‖)
      (fun j => (show Measurable (fun x => mass p (u x) (D.halfTest i (J j) u x)) from
        (hu.abs.pow_const _).mul (hu.mul (D.test_measurable i hu (hJs j).continuous))).aestronglyMeasurable) hmi.norm.integrableOn
    · intro j
      filter_upwards [hEqB j] with x hx
      have hb := clip_bounds (eps_pos j) (v x)
      rw [hx,mass,mass,norm_mul,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg hb.1]
      gcongr
      exact hb.2.1.trans (max_le (abs_nonneg _) (le_abs_self _))
    · filter_upwards [ae_restrict_mem hF] with x hx
      simp_rw [hB _ _ hx,mass]
      have h := ((clip_limit (v x)).const_mul (u x)).const_mul (|u x|^(p-2))
      by_cases ht : 0<v x
      · simpa only [S,indicator_of_mem (show x∈S from ht),max_eq_right ht.le,mass] using h
      · simpa only [S,indicator_of_notMem (show x∉S from ht),max_eq_left (le_of_not_gt ht),mul_zero] using h

end Cell

end BlaschkeLebesgue.MixedBoundaryTests

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.LogEstimate

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.Caps BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

theorem signed_positive (hK : IsCompact K) {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hSign : ∀ᵐ x ∂volume.restrict (D.region 0), flux p (G x) (coeff D.independent 0) ≤ 0)
    {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P) (hdiag : ∀ a, P (a,a)=0) :
    let A := D.region 0 ∩ {x | 0<D.rawValue P u x}
    firstEigenvalue K p * (∫ x in A, mass p (u x) (D.rawValue P u x)) ≤
      ∫ x in A, flux p (G x) (D.rawGradient P u G x) := by
  obtain ⟨hf,hm⟩ := D.positive_integral_limits 0 hp hP hcP (hdiag 0) hu hg hz.1 hz.2.1
  apply le_of_tendsto_of_tendsto (hm.const_mul (firstEigenvalue K p)) hf (.of_forall fun j => ?_)
  obtain ⟨δ,hδ,hflat⟩ := clip_comp_flat hP hcP hdiag (eps_pos j)
  exact D.signed_equation hK hp hz hu hg he hSign ((smooth_clip _).comp hP)
    (hcP.comp_left (clip_zero (eps_pos j) (eps_pos j).le)) hδ hflat (fun x => (clip_bounds (eps_pos j) (P x)).1)

theorem even_positive (hK : IsCompact K) {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    {n : Plane} (hn : ‖n‖=1) (hnK : MapsTo (mirror n 0) K K)
    (hside : ∀ x, 0≤⟪n,x⟫ ↔ 0≤D.X 1 x) (hside' : ∀ x, 0<⟪n,x⟫ ↔ 0<D.X 1 x)
    (husym : ∀ᵐ x, u (mirror n 0 x)=u x)
    {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P) (hdiag : ∀ a, P (a,a)=0) :
    let A := D.region 1 ∩ {x | 0<D.rawValue P u x}
    (∫ x in A, flux p (G x) (D.rawGradient P u G x)) =
      firstEigenvalue K p * ∫ x in A, mass p (u x) (D.rawValue P u x) := by
  obtain ⟨hf,hm⟩ := D.positive_integral_limits 1 hp hP hcP (hdiag 0) hu hg hz.1 hz.2.1
  apply tendsto_nhds_unique hf
  apply (hm.const_mul (firstEigenvalue K p)).congr
  intro j
  obtain ⟨δ,hδ,hflat⟩ := clip_comp_flat hP hcP hdiag (eps_pos j)
  exact (D.even_equation hK hp hz hu hg he hn hnK hside hside' husym ((smooth_clip _).comp hP)
    (hcP.comp_left (clip_zero (eps_pos j) (eps_pos j).le)) hδ hflat).symm

noncomputable def swappedGradient (P : ℝ×ℝ→ℝ) (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ) (x : Plane) :
    Plane→L[ℝ]ℝ := (fderiv ℝ P (u (D.E x),u x) (1,0)) • reflectedG D.E G x +
      (fderiv ℝ P (u (D.E x),u x) (0,1)) • G x

theorem pull_gradient (P : ℝ×ℝ→ℝ) (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ) (x : Plane) :
    reflectedG D.E (D.rawGradient P u G) x = D.swappedGradient P u G x := by
  let L := (ℝ ∙ (D.b-D.a))ᗮ.reflection
  ext z
  change (fderiv ℝ P (u (D.E x),u (D.E (D.E x))) (1,0))*(G (D.E x) (L z))+
    (fderiv ℝ P (u (D.E x),u (D.E (D.E x))) (0,1))*(G (D.E (D.E x)) (L (L z)))=_
  rw [show D.E (D.E x)=x from bisect_involutive _ _ _,show L (L z)=z from Submodule.reflection_reflection _ _]
  rfl

theorem even_positive_reflected (hK : IsCompact K) {p : ℝ} (hp : 1<p) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hz : ZeroTraceTrial K p u G) (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    {n : Plane} (hn : ‖n‖=1) (hnK : MapsTo (mirror n 0) K K)
    (hside : ∀ x, 0≤⟪n,x⟫ ↔ 0≤D.X 1 x) (hside' : ∀ x, 0<⟪n,x⟫ ↔ 0<D.X 1 x)
    (husym : ∀ᵐ x, u (mirror n 0 x)=u x)
    {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P) (hcP : HasCompactSupport P) (hdiag : ∀ a, P (a,a)=0) :
    let v := u ∘ D.E
    let A := D.region 0 ∩ {x | 0<P (v x,u x)}
    (∫ x in A, flux p (reflectedG D.E G x) (D.swappedGradient P u G x)) =
      firstEigenvalue K p * ∫ x in A, mass p (v x) (P (v x,u x)) := by
  let A := D.region 0 ∩ {x | 0<P (u (D.E x),u x)}
  have h := D.even_positive hK hp hz hu hg he hn hnK hside hside' husym hP hcP hdiag
  have hE : D.E '' A = D.region 1 ∩ {x | 0<D.rawValue P u x} := by
    ext x
    obtain ⟨y,rfl⟩ := D.E.surjective x
    simp only [mem_image,D.E.injective.eq_iff,exists_eq_right,mem_inter_iff,mem_ofPred_eq]
    have hr : D.E y∈D.region 1 ↔ y∈D.region 0 := D.reflected_region 0 y
    rw [hr,rawValue,show D.E (D.E y)=y from bisect_involutive _ _ _]
    rfl
  dsimp only at h ⊢
  rw [←hE,(rigid_measurePreserving D.E).setIntegral_image_emb D.E.toHomeomorph.measurableEmbedding,
    (rigid_measurePreserving D.E).setIntegral_image_emb D.E.toHomeomorph.measurableEmbedding] at h
  have hQ (x : Plane) : flux p (reflectedG D.E G x) (D.swappedGradient P u G x) =
      flux p (G (D.E x)) (D.rawGradient P u G (D.E x)) := by
    rw [←D.pull_gradient]; exact rigid_flux _ _ _ _
  simpa only [hQ,comp_apply,rawValue,show ∀ x, D.E (D.E x)=x from bisect_involutive _ _] using h

theorem actual_normal_sign {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (i : Side) {G : Plane→Plane→L[ℝ]ℝ} (p : ℝ)
    (hdir : ∀ n : Plane, ‖n‖=1 → MapsTo (mirror n 0) (circularHexagon r u) (circularHexagon r u) →
      ∀ᵐ x, 0<⟪n,x⟫ → G x n≤0) :
    let D := actualCell hlo hhi hu i
    ∀ᵐ x ∂volume.restrict (D.region 0), flux p (G x) (coeff D.independent 0)≤0 := by
  let D := actualCell hlo hhi hu i
  obtain ⟨n,m,hn,hm,hnK,hmK,_,_,hside,s,t,hs,ht,hN⟩ := actual_cell_normals hlo hhi hu i
  have H : ∀ᵐ x, x∈D.region 0 → flux p (G x) (coeff D.independent 0)≤0 := by
    filter_upwards [hdir n hn hnK,hdir m hm hmK,mirror_gap_conull hn 0,mirror_gap_conull hm 0] with x hx hy hxn hxm hF
    have hc : x∈chordCone D.q D.a D.b ∩ ball D.c 1 := ⟨⟨_,_,hF.1.1.le,hF.1.1.le.trans hF.1.2.le,
      coord_expansion D.independent x⟩,hF.2⟩
    obtain ⟨hx1,hx2⟩ := hside x hc
    have h1 := hx (lt_of_le_of_ne hx1 hxn.symm)
    have h2 := hy (lt_of_le_of_ne hx2 hxm.symm)
    unfold flux
    rw [hN,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have hn' : ⟪(InnerProductSpace.toDual ℝ Plane).symm (G x),n⟫=G x n :=
      InnerProductSpace.toDual_symm_apply
    have hm' : ⟪(InnerProductSpace.toDual ℝ Plane).symm (G x),m⟫=G x m :=
      InnerProductSpace.toDual_symm_apply
    rw [hn',hm']
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _)
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs h1) (mul_nonpos_of_nonneg_of_nonpos ht h2))
  exact (ae_restrict_iff' (D.open_region 0).measurableSet).mpr H

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter Function Metric Topology

open scoped ContDiff

open BlaschkeLebesgue.LogRegularization

namespace BlaschkeLebesgue.PiconeRange

private noncomputable def bump (M : ℝ) : ContDiffBump (0:ℝ) :=
  ⟨|M|+1,|M|+2,by positivity,by linarith⟩

private noncomputable def χ (M : ℝ) (z : ℝ×ℝ) := bump M z.1*bump M z.2

private theorem χc (M : ℝ) : HasCompactSupport (χ M) := by
  have h := (bump M).hasCompactSupport
  apply (h.prod h).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  rintro ⟨a,b⟩ hab
  change bump M a*bump M b≠0 at hab
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hab),subset_tsupport _ (right_ne_zero_of_mul hab)⟩

private lemma χ_one {M a b : ℝ} (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) :
    χ M =ᶠ[𝓝 (a,b)] fun _ => 1 := by
  have hball {t : ℝ} (ht : t∈Icc 0 M) : t∈ball 0 (bump M).rIn := by
    change dist t 0 < |M|+1
    rw [dist_zero_right,Real.norm_of_nonneg ht.1]
    linarith [ht.2,le_abs_self M]
  have h1 := (continuous_fst.tendsto (a,b)).eventually ((bump M).eventuallyEq_one_of_mem_ball (hball ha))
  have h2 := (continuous_snd.tendsto (a,b)).eventually ((bump M).eventuallyEq_one_of_mem_ball (hball hb))
  filter_upwards [h1,h2] with z hz1 hz2
  exact (congrArg₂ (·*·) hz1 hz2).trans (one_mul _)

private noncomputable def raw (p ε : ℝ) (z : ℝ×ℝ) :=
  (floorShift ε z.2)^p*(floorShift ε z.1)^(1-p)-floorShift ε z.1

noncomputable def upper (p ε M : ℝ) (z : ℝ×ℝ) := χ M z*raw p ε z

noncomputable def lower (p ε M : ℝ) (z : ℝ×ℝ) := -upper p ε M z

theorem upper_smooth (p M : ℝ) {ε : ℝ} (hε : 0<ε) : ContDiff ℝ ∞ (upper p ε M) := by
  have hne (z : ℝ) := (lt_of_lt_of_le (half_pos hε) (floorShift_bound hε z)).ne'
  apply (((bump M).contDiff.comp contDiff_fst).mul ((bump M).contDiff.comp contDiff_snd)).mul
  exact ((((floorShift_smooth ε).rpow_const_of_ne hne).comp contDiff_snd).mul
    (((floorShift_smooth ε).rpow_const_of_ne hne).comp contDiff_fst)).sub ((floorShift_smooth ε).comp contDiff_fst)

theorem lower_smooth (p M : ℝ) {ε : ℝ} (hε : 0<ε) : ContDiff ℝ ∞ (lower p ε M) :=
  (upper_smooth p M hε).neg

theorem upper_compact (p ε M : ℝ) : HasCompactSupport (upper p ε M) := (χc M).mul_right

theorem lower_compact (p ε M : ℝ) : HasCompactSupport (lower p ε M) := (upper_compact p ε M).neg

theorem upper_diag (p M : ℝ) {ε : ℝ} (hε : 0<ε) (t : ℝ) : upper p ε M (t,t)=0 := by
  have hpos := lt_of_lt_of_le (half_pos hε) (floorShift_bound hε t)
  simp only [upper,raw,←Real.rpow_add hpos,add_sub_cancel,Real.rpow_one,sub_self,mul_zero]

theorem lower_diag (p M : ℝ) {ε : ℝ} (hε : 0<ε) (t : ℝ) : lower p ε M (t,t)=0 := by
  simp only [lower,upper_diag p M hε,neg_zero]

private theorem upper_loc {M a b : ℝ} (p ε : ℝ) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    upper p ε M =ᶠ[𝓝 (a,b)] raw p ε := by
  filter_upwards [χ_one ha hb] with z hz
  change χ M z*raw p ε z=raw p ε z
  rw [hz,one_mul]

theorem upper_value {p ε M a b : ℝ} (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    upper p ε M (a,b)=(b+ε)^p*(a+ε)^(1-p)-(a+ε) := by
  rw [(upper_loc p ε ha hb).eq_of_nhds,raw,floorShift_eq hε ha.1,floorShift_eq hε hb.1]

theorem lower_value {p ε M a b : ℝ} (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    lower p ε M (a,b)=(a+ε)-(b+ε)^p*(a+ε)^(1-p) := by
  rw [lower,upper_value hε ha hb]; ring

private lemma value_sign {a b p : ℝ} (ha : 0<a) (hb : 0<b) (hp : 0<p) :
    (0<b^p*a^(1-p)-a ↔ a<b) ∧ (0<a-b^p*a^(1-p) ↔ b<a) := by
  have he : a=a^p*a^(1-p) := by rw [←Real.rpow_add ha,show p+(1-p)=1 by ring,Real.rpow_one]
  have hB : 0<a^(1-p) := Real.rpow_pos_of_pos ha _
  constructor
  · rw [sub_pos]; nth_rw 1 [he]
    rw [mul_lt_mul_iff_left₀ hB,Real.rpow_lt_rpow_iff ha.le hb.le hp]
  · rw [sub_pos]; nth_rw 2 [he]
    rw [mul_lt_mul_iff_left₀ hB,Real.rpow_lt_rpow_iff hb.le ha.le hp]

theorem upper_pos_iff {p ε M a b : ℝ} (hp : 0<p) (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    0<upper p ε M (a,b) ↔ a<b := by
  rw [upper_value hε ha hb,(value_sign (add_pos_of_nonneg_of_pos ha.1 hε) (add_pos_of_nonneg_of_pos hb.1 hε) hp).1,
    add_lt_add_iff_right]

theorem lower_pos_iff {p ε M a b : ℝ} (hp : 0<p) (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) :
    0<lower p ε M (a,b) ↔ b<a := by
  rw [lower_value hε ha hb,(value_sign (add_pos_of_nonneg_of_pos ha.1 hε) (add_pos_of_nonneg_of_pos hb.1 hε) hp).2,
    add_lt_add_iff_right]

theorem upper_deriv {p ε M a b : ℝ} (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) (w : ℝ×ℝ) :
    fderiv ℝ (upper p ε M) (a,b) w =
      ((1-p)*((b+ε)/(a+ε))^p-1)*w.1 + (p*((b+ε)/(a+ε))^(p-1))*w.2 := by
  let z := (a,b)
  have hs := (floorShift_deriv_nonnegative hε ha.1).comp_hasFDerivAt z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have ht := (floorShift_deriv_nonnegative hε hb.1).comp_hasFDerivAt z (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have ha0 := add_pos_of_nonneg_of_pos ha.1 hε
  have hb0 := add_pos_of_nonneg_of_pos hb.1 hε
  have hs0 : 0<floorShift ε a := (floorShift_eq hε ha.1) ▸ ha0
  have ht0 : 0<floorShift ε b := (floorShift_eq hε hb.1) ▸ hb0
  have hd1 := (Real.hasDerivAt_rpow_const (x := floorShift ε a) (p := 1-p) (Or.inl hs0.ne')).comp_hasFDerivAt z hs
  have hd2 := (Real.hasDerivAt_rpow_const (x := floorShift ε b) (p := p) (Or.inl ht0.ne')).comp_hasFDerivAt z ht
  have e := ((hd2.fun_mul hd1).fun_sub hs).fderiv
  rw [(upper_loc p ε ha hb).fderiv_eq]
  change fderiv ℝ (raw p ε) z w=_
  change fderiv ℝ (raw p ε) z=_ at e
  rw [e]
  have fst (v : ℝ×ℝ) : (ContinuousLinearMap.fst ℝ ℝ ℝ) v=v.1 := rfl
  have snd (v : ℝ×ℝ) : (ContinuousLinearMap.snd ℝ ℝ ℝ) v=v.2 := rfl
  simp only [Function.comp_apply,z,one_smul,sub_apply,add_apply,
    smul_apply,smul_eq_mul,fst,snd,
    floorShift_eq hε ha.1,floorShift_eq hε hb.1]
  rw [show 1-p-1 = -p by ring,show 1-p = -(p-1) by ring,Real.rpow_neg ha0.le,Real.rpow_neg ha0.le,
    Real.div_rpow hb0.le ha0.le,Real.div_rpow hb0.le ha0.le]
  ring

theorem lower_deriv {p ε M a b : ℝ} (hε : 0<ε) (ha : a∈Icc 0 M) (hb : b∈Icc 0 M) (w : ℝ×ℝ) :
    fderiv ℝ (lower p ε M) (a,b) w =
      -(((1-p)*((b+ε)/(a+ε))^p-1)*w.1 + (p*((b+ε)/(a+ε))^(p-1))*w.2) := by
  change fderiv ℝ (-(upper p ε M)) (a,b) w=_
  rw [fderiv_neg,neg_apply,upper_deriv hε ha hb]

end BlaschkeLebesgue.PiconeRange

end

section

open Filter Set MeasureTheory Topology

open scoped RealInnerProductSpace

namespace BlaschkeLebesgue.HexagonComparison

noncomputable def remainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p t : ℝ) (a b : E) : ℝ :=
  ‖a‖ ^ p + (p-1) * t ^ p * ‖b‖ ^ p - p*t^(p-1)*‖b‖^(p-2)*⟪b,a⟫

noncomputable def massDefect (p e u v : ℝ) : ℝ :=
  ((v+e)^p - (u+e)^p) * ((v/(v+e))^(p-1) - (u/(u+e))^(p-1))

private theorem massDefect_bound {p e u v M : ℝ} (hp : 1 < p)
    (he : 0 < e) (he' : e ≤ 1) (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ M) (hv' : v ≤ M) :
    |massDefect p e u v| ≤ (M+1)^p := by
  have hp' : 0 ≤ p := by linarith
  have aux (x : ℝ) (hx : 0 < x) (hM : x ≤ M) :
      0 ≤ (x+e)^p ∧ (x+e)^p ≤ (M+1)^p ∧
      0 ≤ (x/(x+e))^(p-1) ∧ (x/(x+e))^(p-1) ≤ 1 := by
    refine ⟨by positivity, Real.rpow_le_rpow (by positivity) (by linarith) hp', by positivity, ?_⟩
    exact Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).2 (by linarith)) (by linarith)
  obtain ⟨hu0, hu1, hu2, hu3⟩ := aux u hu hu'
  obtain ⟨hv0, hv1, hv2, hv3⟩ := aux v hv hv'
  rw [massDefect, abs_mul]
  calc
    _ ≤ (M+1)^p * 1 := mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
    _ = _ := mul_one _

private theorem massDefect_tendsto {p u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => massDefect p (e n) u v) atTop (𝓝 0) := by
  have hU : Tendsto (fun n => u+e n) atTop (𝓝 u) := by simpa using he.const_add u
  have hV : Tendsto (fun n => v+e n) atTop (𝓝 v) := by simpa using he.const_add v
  have hrU := (tendsto_const_nhds (x := u)).div hU hu.ne'
  have hrV := (tendsto_const_nhds (x := v)).div hV hv.ne'
  have h := ((hV.rpow_const (p := p) (Or.inl hv.ne')).sub
    (hU.rpow_const (p := p) (Or.inl hu.ne'))).mul
    ((hrV.rpow_const (p := p-1) (Or.inl (div_ne_zero hv.ne' hv.ne'))).sub
      (hrU.rpow_const (p := p-1) (Or.inl (div_ne_zero hu.ne' hu.ne'))))
  simpa [massDefect, hu.ne', hv.ne'] using h

private theorem continuous_remainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (a b : E) {t : ℝ} (ht : 0 < t) : ContinuousAt (fun s => remainder p s a b) t := by
  unfold remainder
  have h (q : ℝ) : ContinuousAt (fun s : ℝ => s ^ q) t :=
    continuousAt_id.rpow_const (Or.inl ht.ne')
  exact (continuousAt_const.add ((continuousAt_const.mul (h p)).mul continuousAt_const)).sub
    (((continuousAt_const.mul (h (p-1))).mul continuousAt_const).mul continuousAt_const)

theorem ae_proportional_of_mixed_tests {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ] {u v : X → ℝ} (gu gv : X → E) {p M eig : ℝ}
    (hp : 1 < p) (hum : AEMeasurable u μ) (hvm : AEMeasurable v μ)
    (hpos : ∀ᵐ x ∂μ, 0 < u x ∧ 0 < v x ∧ u x ≤ M ∧ v x ≤ M)
    (hInt : ∀ e : ℝ, 0 < e →
      Integrable (fun x => remainder p ((v x+e)/(u x+e)) (gv x) (gu x) +
        remainder p ((u x+e)/(v x+e)) (gu x) (gv x)) μ)
    (hweak : ∀ e : ℝ, 0 < e →
      (∫ x, remainder p ((v x+e)/(u x+e)) (gv x) (gu x) +
        remainder p ((u x+e)/(v x+e)) (gu x) (gv x) ∂μ)
        ≤ eig * ∫ x, massDefect p e (u x) (v x) ∂μ) :
    ∀ᵐ x ∂μ, gv x = (v x / u x) • gu x := by
  let e (n : ℕ) := (1/2:ℝ)^n
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he1 (n : ℕ) : e n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let R (ε : ℝ) (x : X) := remainder p ((v x+ε)/(u x+ε)) (gv x) (gu x) +
    remainder p ((u x+ε)/(v x+ε)) (gu x) (gv x)
  have hR (ε : ℝ) (hε : 0 ≤ ε) : ∀ᵐ x ∂μ, 0 ≤ R ε x := by
    filter_upwards [hpos] with x hx
    obtain ⟨hu,hv,-,-⟩ := hx
    exact add_nonneg (picone_remainder hp (div_pos (by positivity) (by positivity)) _ _).1
      (picone_remainder hp (div_pos (by positivity) (by positivity)) _ _).1
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => min (R (e n) x) 1) atTop (𝓝 (min (R 0 x) 1)) := by
    filter_upwards [hpos] with x hx
    obtain ⟨hu,hv,-,-⟩ := hx
    have hU := he0.const_add (u x)
    have hV := he0.const_add (v x)
    have hr := (continuous_remainder p (gv x) (gu x) (div_pos (by positivity : 0 < v x+0)
      (by positivity : 0 < u x+0))).tendsto.comp (hV.div hU (by positivity))
    have hs := (continuous_remainder p (gu x) (gv x) (div_pos (by positivity : 0 < u x+0)
      (by positivity : 0 < v x+0))).tendsto.comp (hU.div hV (by positivity))
    exact (hr.add hs).min tendsto_const_nhds
  have hbound (ε : ℝ) (hε : 0 ≤ ε) : ∀ᵐ x ∂μ, ‖min (R ε x) 1‖ ≤ (1:ℝ) := by
    filter_upwards [hR ε hε] with x hx
    rw [Real.norm_of_nonneg (le_min hx zero_le_one)]
    exact min_le_right _ _
  have hcap (n : ℕ) : Integrable (fun x => min (R (e n) x) 1) μ :=
    (integrable_const (1:ℝ)).mono'
      (((hInt _ (he n)).aemeasurable.min aemeasurable_const).aestronglyMeasurable) (hbound _ (he n).le)
  have hc := tendsto_integral_of_dominated_convergence _ (fun n => (hcap n).aestronglyMeasurable)
    (integrable_const (1:ℝ)) (fun n => hbound _ (he n).le) hlim
  have hd : Tendsto (fun n => ∫ x, massDefect p (e n) (u x) (v x) ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (M+1)^p)
    · intro n
      unfold massDefect
      exact (by fun_prop : AEMeasurable _ μ).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [hpos] with x hx
      exact massDefect_bound hp (he n) (he1 n) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    · filter_upwards [hpos] with x hx using massDefect_tendsto hx.1 hx.2.1 he0
  have hz : (∫ x, min (R 0 x) 1 ∂μ) ≤ 0 := by
    have hb := hd.const_mul eig
    rw [mul_zero] at hb
    refine le_of_tendsto_of_tendsto hc hb (Eventually.of_forall fun n => ?_)
    exact (integral_mono (hcap n) (hInt _ (he n)) (fun x => min_le_left _ _)).trans (hweak _ (he n))
  have hi : Integrable (fun x => min (R 0 x) 1) μ :=
    (integrable_const (1:ℝ)).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hcap n).aestronglyMeasurable) hlim) (hbound _ le_rfl)
  have hn : 0 ≤ᵐ[μ] (fun x => min (R 0 x) 1) := by
    filter_upwards [hR 0 le_rfl] with x hx using le_min hx zero_le_one
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm hz (integral_nonneg_of_ae hn))
  filter_upwards [heq,hpos] with x hx hposx
  obtain ⟨hu,hv,-,-⟩ := hposx
  have h1 := picone_remainder hp (div_pos hv hu) (gv x) (gu x)
  have h2 := picone_remainder hp (div_pos hu hv) (gu x) (gv x)
  apply h1.2.mp
  change min (R 0 x) 1 = 0 at hx
  simp only [R, remainder, add_zero] at hx
  rcases min_cases _ (1:ℝ) with hl | hr
  · rw [hl.1] at hx
    linarith [h1.1, h2.1]
  · rw [hr.1] at hx
    norm_num at hx

noncomputable def weakFluxDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p s t : ℝ) (a b : E) : ℝ :=
    ⟪‖b‖^(p-2) • b, b - ((p*s^(p-1)) • a - ((p-1)*s^p) • b)⟫ -
    ⟪‖a‖^(p-2) • a, ((p*t^(p-1)) • b - ((p-1)*t^p) • a) - a⟫

noncomputable def lowerTest (p e : ℝ) {E : Type*} (u v : E → ℝ) (x : E) : ℝ :=
  (v x + e) - (u x + e)^p * (v x + e)^(1-p)

noncomputable def upperTest (p e : ℝ) {E : Type*} (u v : E → ℝ) (x : E) : ℝ :=
  (v x + e)^p * (u x + e)^(1-p) - (u x + e)

theorem mass_tests_eq_defect {E : Type*} {u v : E → ℝ} {x : E} {p e : ℝ}
    (hu : 0 < u x) (hv : 0 < v x) (he : 0 < e) :
    (v x)^(p-1) * lowerTest p e u v x - (u x)^(p-1) * upperTest p e u v x =
      massDefect p e (u x) (v x) := by
  have hU : 0 < u x+e := by positivity
  have hV : 0 < v x+e := by positivity
  have hpow (w : ℝ) (hw : 0 < w) : w^p = w^(p-1)*w := by
    rw [← Real.rpow_add_one hw.ne', sub_add_cancel]
  have hinv (w : ℝ) (hw : 0 < w) : w^(1-p) = (w^(p-1))⁻¹ := by
    rw [show 1-p = -(p-1) by ring, Real.rpow_neg hw.le]
  unfold lowerTest upperTest massDefect
  rw [Real.div_rpow hv.le hV.le, Real.div_rpow hu.le hU.le, hpow _ hU, hpow _ hV,
    hinv _ hU, hinv _ hV]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hU (p-1)), ne_of_gt (Real.rpow_pos_of_pos hV (p-1))]

theorem weakFluxDiff_eq_remainders {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 < p) (s t : ℝ) (a b : E) :
    weakFluxDiff p s t a b =
    remainder p t b a + remainder p s a b := by
  unfold weakFluxDiff
  have norm_pow (w : E) : ‖w‖^(p-2) * ‖w‖^2 = ‖w‖^p := by
    by_cases hw : w = 0
    · simp [hw, Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← Real.rpow_add_natCast (norm_ne_zero_iff.mpr hw), Nat.cast_ofNat, sub_add_cancel]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    remainder]
  linear_combination (1+(p-1)*s^p) * norm_pow b + (1+(p-1)*t^p) * norm_pow a

end BlaschkeLebesgue.HexagonComparison

end

section

open Set

open scoped RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.HexagonComparison BlaschkeLebesgue.MixedBoundaryTests

namespace BlaschkeLebesgue.PiconeRange

theorem flux_bridge {p ε M u v : ℝ} (hε : 0<ε) (hu : u∈Icc 0 M) (hv : v∈Icc 0 M)
    (G H : Plane →L[ℝ] ℝ) :
    flux p H (fderiv ℝ (lower p ε M) (v,u) (1,0) • H + fderiv ℝ (lower p ε M) (v,u) (0,1) • G) -
    flux p G (fderiv ℝ (upper p ε M) (u,v) (1,0) • G + fderiv ℝ (upper p ε M) (u,v) (0,1) • H) =
    weakFluxDiff p ((u+ε)/(v+ε)) ((v+ε)/(u+ε))
      ((InnerProductSpace.toDual ℝ Plane).symm G) ((InnerProductSpace.toDual ℝ Plane).symm H) := by
  rw [lower_deriv hε hv hu,lower_deriv hε hv hu,upper_deriv hε hu hv,upper_deriv hε hu hv]
  simp only [flux,weakFluxDiff,mul_zero,mul_one,zero_add,add_zero,map_add,map_smul,
    real_inner_smul_left,real_inner_smul_right,inner_add_right,inner_sub_right,LinearIsometryEquiv.norm_map]
  ring

theorem mass_bridge {p ε M u v : ℝ} (hε : 0<ε) (hu : 0<u) (hv : 0<v) (huM : u≤M) (hvM : v≤M) :
    mass p v (lower p ε M (v,u))-mass p u (upper p ε M (u,v)) = massDefect p ε u v := by
  have hm (t s : ℝ) (ht : 0<t) : mass p t s=t^(p-1)*s := by
    rw [mass,abs_of_nonneg ht.le,←mul_assoc,←Real.rpow_add_one ht.ne',show p-2+1=p-1 by ring]
  rw [hm _ _ hv,hm _ _ hu,lower_value hε ⟨hv.le,hvM⟩ ⟨hu.le,huM⟩,
    upper_value hε ⟨hu.le,huM⟩ ⟨hv.le,hvM⟩]
  exact mass_tests_eq_defect (u := fun _ : Unit => u) (v := fun _ => v) (x := ()) hu hv hε

end BlaschkeLebesgue.PiconeRange

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.LogEstimate

lemma power_cutoff {p : ℝ} (hp : 1 < p) {K S : Set Plane} (hS : IsCompact S)
    (hSne : S.Nonempty) (hs : S ⊆ interior K) :
    ∃ (η : Plane → ℝ) (m C : ℝ), ContDiff ℝ ∞ η ∧ tsupport η ⊆ interior K ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ 0 < m ∧ (∀ x ∈ S, m ≤ η x) ∧ 0 ≤ C ∧
        ∀ x, ‖fderiv ℝ η x‖ ≤ C*(η x)^((p-1)/p) := by
  obtain ⟨δ,hδ,hδs⟩ := hS.exists_cthickening_subset_open isOpen_interior hs
  obtain ⟨ζ,hsζ,hζ,hζr⟩ := (isOpen_thickening (E := S) (δ := δ)).exists_contDiff_support_eq (n := ⊤)
  have hζb (x : Plane) := hζr (mem_range_self x)
  have hζp x (hx : x ∈ S) : 0 < ζ x := by
    have hmem : x ∈ support ζ := hsζ ▸ (self_subset_thickening hδ S hx)
    exact (hζb x).1.lt_of_ne (Ne.symm hmem)
  have hζc : HasCompactSupport ζ := by
    apply (hS.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _)
    rw [tsupport,hsζ]
    exact closure_thickening_subset_cthickening _ _
  obtain ⟨N,hN⟩ := exists_nat_ge p
  let η := fun x => ζ x ^ (N+1)
  have hη : ContDiff ℝ ∞ η := hζ.pow _
  have hηb x : 0 ≤ η x ∧ η x ≤ 1 := ⟨pow_nonneg (hζb x).1 _,pow_le_one₀ (hζb x).1 (hζb x).2⟩
  obtain ⟨x₀,h₀,hmin⟩ := hS.exists_isMinOn hSne hη.continuous.continuousOn
  obtain ⟨D,hD⟩ := (hζc.fderiv ℝ).exists_bound_of_continuous (hζ.continuous_fderiv (by simp))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let C := ((N:ℝ)+1)*D
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) hD0
  refine ⟨η,η x₀,C,hη,?_,hηb,pow_pos (hζp _ h₀) _,fun x hx => hmin hx,hC0,?_⟩
  · have hsub : support η ⊆ support ζ := by
      intro x hx
      contrapose! hx
      simpa [η,mem_support] using (show ζ x = 0 by simpa only [notMem_support] using hx)
    exact (closure_mono hsub).trans (by rw [hsζ]; exact (closure_thickening_subset_cthickening _ _).trans hδs)
  intro x
  have hd := (hζ.differentiable (by simp) x).hasFDerivAt.pow (N+1)
  have hroot : (ζ x)^N ≤ (η x)^((p-1)/p) := by
    rw [show η x = (ζ x) ^ (N+1) from rfl,← Real.rpow_natCast,← Real.rpow_natCast,
      ← Real.rpow_mul (hζb x).1]
    apply Real.rpow_le_rpow_of_exponent_ge' (hζb x).1 (hζb x).2
    · positivity
    · rw [Nat.cast_add_one,← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans hp)]
      nlinarith
  change ‖fderiv ℝ (fun y => ζ y^(N+1)) x‖ ≤ _
  rw [hd.fderiv,norm_smul,nsmul_eq_mul,Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (hζb x).1 _))]
  simp only [Nat.add_one_sub_one,Nat.cast_add_one]
  calc
    _ ≤ (((N:ℝ)+1)*(η x)^((p-1)/p))*D :=
      mul_le_mul (mul_le_mul_of_nonneg_left hroot (by positivity)) (hD x) (norm_nonneg _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg (hηb x).1 _))
    _ = _ := by dsimp [C]; ring

theorem local_log_energy {p : ℝ} (hp : 1 < p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x)
    (hlambda : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p))
    {S : Set Plane} (hS : IsCompact S) (hSK : S ⊆ interior K) :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → (∫ x in S, (‖G x‖/(u x+ε))^p) ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,by simp⟩
  obtain ⟨η,m,C,hη,hsη,hηb,hm,hηm,hC,hd⟩ := power_cutoff hp hS hne hSK
  obtain ⟨B,hB⟩ := log_caccioppoli hp hK hz hu hG hnn hlambda he hη hsη
    (fun x => (hηb x).1) (fun x => (hηb x).2) hC hd
  refine ⟨B/m,?_⟩
  intro ε hε
  have hp0 := zero_lt_one.trans hp
  let g := fun x => (‖G x‖/(u x+ε))^p
  have hmη := hη.continuous.measurable
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hgn : ∀ᵐ x, 0 ≤ g x := hnn.mono fun x hx => Real.rpow_nonneg
    (div_nonneg (norm_nonneg _) (add_nonneg hx hε.le)) _
  have hgi : Integrable g := by
    apply ((energy_integrable hp0 hz.2.1).const_mul (ε^(-p))).mono' hg.aestronglyMeasurable
    filter_upwards [hnn,hgn] with x hx hx'
    rw [Real.norm_of_nonneg hx']
    change (‖G x‖/(u x+ε))^p ≤ ε^(-p)*‖G x‖^p
    rw [Real.div_rpow (norm_nonneg _) (add_nonneg hx hε.le),div_eq_mul_inv,← Real.rpow_neg (add_nonneg hx hε.le),mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hε (le_add_of_nonneg_left hx) (by linarith))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hηi : Integrable (fun x => η x*g x) := hgi.bdd_mul hmη.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hηb x).1).trans_le (hηb x).2)
  apply (le_div_iff₀ hm).2
  rw [mul_comm,← integral_const_mul]
  calc
    _ ≤ ∫ x in S, η x*g x := by
      apply integral_mono_ae (hgi.integrableOn.const_mul _) hηi.integrableOn
      filter_upwards [ae_restrict_mem hS.measurableSet,ae_restrict_of_ae hgn] with x hx hx' using
        mul_le_mul_of_nonneg_right (hηm _ hx) hx'
    _ ≤ ∫ x, η x*g x := integral_mono_measure Measure.restrict_le_self
      (hgn.mono fun x hx => mul_nonneg (hηb x).1 hx) hηi
    _ ≤ _ := hB ε hε

end BlaschkeLebesgue.LogEstimate

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal ContDiff Convolution

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.ShapeVariation

namespace BlaschkeLebesgue.DirectionalOrder

lemma zeroTrace_integrable {p : ℝ} (hp : 1 ≤ p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) : Integrable u := by
  obtain ⟨hu,_,f,hf,ht,_⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have hfm i : MemLp (f i) (ENNReal.ofReal p) volume := (hf i).1.continuous.memLp_of_hasCompactSupport (hc i)
  obtain ⟨σ,_,hae⟩ := SymmetricMinimizers.exists_ae_subseq (lt_of_lt_of_le zero_lt_one hp) hfm hu ht
  apply ((hu.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp)).integrableOn_isCompact hK).integrable_of_ae_notMem_eq_zero
  filter_upwards [hae] with x hx hnot
  have hfx i : f i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (interior_subset ((hf i).2 h)))
  exact tendsto_nhds_unique hx (by simpa only [hfx] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ))))

theorem outward_test_nonpos {u : Plane → ℝ} (hu : Measurable u) (hi : Integrable u)
    {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ s : ℝ, 0 < s → ∀ᵐ x, ⟪n,x⟫ < s → u (mirror n s x) ≤ u x)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ)
    (hpos : ∀ x, 0 ≤ ψ x) (hhalf : ∀ x, ψ x ≠ 0 → 0 < ⟪n,x⟫) :
    -(∫ x, fderiv ℝ ψ x n * u x) ≤ 0 := by
  obtain ⟨t,ht,ht0,hord'⟩ := exists_ordered_shifts hu hn hord
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hψ (by simp)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hψ.continuous
  let D (i : ℕ) (x : Plane) := (ψ (x - t i • n) - ψ x) / t i
  have hlim (x : Plane) : Tendsto (fun i => D i x) atTop (𝓝 (-(fderiv ℝ ψ x n))) := by
    have hline : HasDerivAt (fun a : ℝ => x - a • n) (-n) 0 := by
      simpa only [one_smul,sub_eq_add_neg,Pi.neg_apply,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const n).neg.const_add x)
    have hd' : HasDerivAt (fun a : ℝ => ψ (x - a • n)) (-(fderiv ℝ ψ x n)) 0 := by
      have h0 : fderiv ℝ ψ (x - (0:ℝ) • n) = fderiv ℝ ψ x := by simp
      simpa [Function.comp_def,h0] using
        ((hψ.differentiable (by simp) (x - (0:ℝ) • n)).hasFDerivAt.comp_hasDerivAt 0 hline)
    have htr : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨ht0,.of_forall fun i => (ht i).1⟩
    simpa [D,div_eq_inv_mul,smul_eq_mul,Function.comp_def] using hd'.tendsto_slope_zero_right.comp htr
  have hbd (i : ℕ) (x : Plane) : ‖D i x‖ ≤ C := by
    rw [show D i x = _ from rfl, norm_div,Real.norm_of_nonneg (ht i).1.le,div_le_iff₀ (ht i).1]
    have hh := hC.dist_le_mul (x-t i • n) x
    simpa [dist_eq_norm, norm_smul,hn,Real.norm_of_nonneg (ht i).1.le] using hh
  have hconv : Tendsto (fun i => ∫ x, D i x * u x) atTop
      (𝓝 (∫ x, -(fderiv ℝ ψ x n) * u x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => C * ‖u x‖)
    · intro i
      exact ((((hψ.continuous.comp (continuous_id.sub continuous_const)).sub hψ.continuous).div_const _
        ).measurable.mul hu).aestronglyMeasurable
    · exact hi.norm.const_mul _
    · exact fun i => ae_of_all _ fun x => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hbd i x) (norm_nonneg _))
    · exact ae_of_all _ fun x => (hlim x).mul_const _
  have hip (s : Plane) : Integrable (fun x => ψ (x-s) * u x) :=
    hi.bdd_mul (hψ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x => hB _)
  have hi0 : Integrable (fun x => ψ x * u x) := hi.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hB)
  have hnon (i : ℕ) : (∫ x, D i x * u x) ≤ 0 := by
    change (∫ x, ((ψ (x-t i • n)-ψ x)/t i)*u x) ≤ 0
    have hid (x : Plane) : ((ψ (x-t i • n)-ψ x)/t i)*u x =
        (ψ (x-t i • n)*u x - ψ x*u x)/t i := by ring
    simp_rw [hid]
    rw [integral_div, integral_sub (hip _) hi0]
    apply div_nonpos_of_nonpos_of_nonneg _ (ht i).1.le
    apply sub_nonpos.2
    rw [← integral_add_right_eq_self (fun x => ψ (x-t i • n)*u x) (t i • n)]
    simp only [add_sub_cancel_right]
    have hsift : Integrable (fun x => ψ x * u (x+t i • n)) := by
      simpa only [Function.comp_def,add_sub_cancel_right] using
        ((measurePreserving_add_right volume (t i • n)).integrable_comp_emb
          (MeasurableEquiv.addRight _).measurableEmbedding).2 (hip (t i • n))
    apply integral_mono_ae hsift hi0
    filter_upwards [hord' i] with x hx
    by_cases hz : ψ x = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (hx (hhalf x hz)) (hpos x)
  simpa only [neg_mul,integral_neg] using le_of_tendsto hconv (.of_forall hnon)

theorem outward_weak_derivative_nonpos {p : ℝ} (hp : 1 ≤ p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) (hu : Measurable u)
    {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ s : ℝ, 0 < s → ∀ᵐ x, ⟪n,x⟫ < s → u (mirror n s x) ≤ u x) :
    ∀ᵐ x, 0 < ⟪n,x⟫ → G x n ≤ 0 := by
  let b (k : ℕ) := 1/((k:ℝ)+1)
  have hb k : 0 < b k := by dsimp [b]; positivity
  let φ (k : ℕ) : ContDiffBump (0 : Plane) := ⟨b k/2,b k,half_pos (hb k),half_lt_self (hb k)⟩
  let v := fun x => G x n
  have hvm : MemLp v (ENNReal.ofReal p) volume :=
    (ContinuousLinearMap.apply ℝ ℝ n).comp_memLp' hz.2.1
  have hbr : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := (2:ℝ)) hbr
    (Eventually.of_forall (fun k => show b k ≤ 2*(b k/2) by linarith))
    (hvm.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp))
  filter_upwards [hae] with x hx hx0
  apply le_of_tendsto hx
  filter_upwards [hbr.eventually_lt_const hx0] with k hk
  let ψ (y : Plane) := (φ k).normed volume (x-y)
  have hψ : ContDiff ℝ 1 ψ := (φ k).contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hψs : HasCompactSupport ψ := by
    have h := (φ k).hasCompactSupport_normed (μ := volume) |>.comp_homeomorph
      ((Homeomorph.neg Plane).trans (Homeomorph.addLeft x))
    change HasCompactSupport (fun y : Plane => (φ k).normed volume (x + -y)) at h
    simpa only [ψ,sub_eq_add_neg] using h
  have hhalf (y : Plane) (hy : ψ y ≠ 0) : 0 < ⟪n,y⟫ := by
    have hmem : x-y ∈ support ((φ k).normed volume) := hy
    rw [(φ k).support_normed_eq] at hmem
    have hlen : ‖x-y‖ < (φ k).rOut := by simpa only [mem_ball, dist_zero_right] using hmem
    have hinner := real_inner_le_norm n (x-y)
    rw [hn,one_mul,inner_sub_right] at hinner
    linarith
  have hnon := outward_test_nonpos hu (zeroTrace_integrable hp hK hz) hn hord hψ hψs
    (fun y => (φ k).nonneg_normed _) hhalf
  rw [← weak_integration_by_parts hp hK hz hψ hψs n] at hnon
  rw [convolution_eq_swap]
  exact hnon

end BlaschkeLebesgue.DirectionalOrder

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.GroundStateConvexity

open BlaschkeLebesgue.DirectionalOrder BlaschkeLebesgue.LogRegularization

namespace BlaschkeLebesgue.LogEstimate

noncomputable def positiveIndicator (u : Plane → ℝ) (x : Plane) : ℝ :=
  if 0 < u x then 1 else 0

private noncomputable def eps_PositivityIndicator (k : ℕ) := Real.exp (-((k:ℝ)+1))

private noncomputable def factor (k : ℕ) := 1/((k:ℝ)+1)

private theorem eps_pos_PositivityIndicator (k : ℕ) : 0 < eps_PositivityIndicator k := Real.exp_pos _

private theorem eps_le (k : ℕ) : eps_PositivityIndicator k ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private theorem eps_lim_PositivityIndicator : Tendsto eps_PositivityIndicator atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

private theorem factor_lim : Tendsto factor atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private theorem normalized_log_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => factor k*logShift (eps_PositivityIndicator k) t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    simp [logShift_zero (eps_pos_PositivityIndicator _)]
  simp only [if_pos ht]
  have hL := (Real.continuousAt_log ht.ne').tendsto.comp (by simpa only [add_zero] using eps_lim_PositivityIndicator.const_add t)
  have ha := (factor_lim.mul hL).add_const 1
  rw [zero_mul,zero_add] at ha
  apply ha.congr
  intro k
  rw [(logShift_formula (eps_pos_PositivityIndicator _) ht.le).1]
  simp only [eps_PositivityIndicator,Real.log_exp,factor,Function.comp_apply]
  field_simp
  ring

private theorem normalized_log_bound {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ‖factor k*logShift (eps_PositivityIndicator k) t‖ ≤ 1+t := by
  rw [(logShift_formula (eps_pos_PositivityIndicator _) ht).1]
  have ha : Real.log (eps_PositivityIndicator k) ≤ Real.log (t+eps_PositivityIndicator k) := Real.log_le_log (eps_pos_PositivityIndicator _) (by linarith)
  have hb : Real.log (t+eps_PositivityIndicator k) ≤ t := by linarith [Real.log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos ht (eps_pos_PositivityIndicator k)),eps_le k]
  have hf : 0 ≤ factor k := by dsimp [factor]; positivity
  have hf1 : factor k ≤ 1 := (div_le_one (by positivity : 0<(k:ℝ)+1)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [Real.norm_of_nonneg (mul_nonneg hf (sub_nonneg.mpr ha)),mul_sub]
  have hk : factor k * Real.log (eps_PositivityIndicator k) = -1 := by
    simp only [factor,eps_PositivityIndicator,Real.log_exp]
    field_simp
  rw [hk]
  linarith [mul_le_mul_of_nonneg_left hb hf,mul_le_of_le_one_left ht hf1]

theorem positiveIndicator_derivative_zero {p : ℝ} (hp : 1 < p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x)
    (hlambda : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsψ : tsupport ψ ⊆ interior K) (n : Plane) :
    (∫ x, fderiv ℝ ψ x n * positiveIndicator u x) = 0 := by
  let S := tsupport ψ
  have hS : IsCompact S := hK.of_isClosed_subset (isClosed_tsupport _) (hsψ.trans interior_subset)
  have hψs : HasCompactSupport ψ := hS
  let A (x : Plane) := fderiv ℝ ψ x n
  have hA : Continuous A := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hAs : HasCompactSupport A := hψs.fderiv_apply ℝ n
  have hui := zeroTrace_integrable hp.le hK hz
  obtain ⟨B,hB⟩ := local_log_energy hp hK hz hu hG hnn hlambda he hS hsψ
  let Y (k : ℕ) (x : Plane) := logShift (eps_PositivityIndicator k) (u x)
  have hmY k : Measurable (Y k) := (logShift_smooth (eps_pos_PositivityIndicator k)).continuous.measurable.comp hu
  have hYi k := hz.smooth_comp hK hp.le (logShift_smooth (eps_pos_PositivityIndicator k)) (logShift_zero (eps_pos_PositivityIndicator k))
    (C := ⟨1/(eps_PositivityIndicator k/2),by have := eps_pos_PositivityIndicator k; positivity⟩) (logShift_deriv_bound (eps_pos_PositivityIndicator k))
  have hident k := weak_integration_by_parts hp.le hK (hYi k) (ψ := ψ) hψ hψs n
  have hlimA : Tendsto (fun k => ∫ x, A x * (factor k * Y k x)) atTop
      (𝓝 (∫ x, A x*positiveIndicator u x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖A x‖ + ‖A x‖*‖u x‖)
    · exact fun k => (hA.measurable.mul (measurable_const.mul (hmY k))).aestronglyMeasurable
    · obtain ⟨C,hC⟩ := hAs.exists_bound_of_continuous hA
      exact (hA.integrable_of_hasCompactSupport hAs).norm.add (hui.norm.bdd_mul
        hA.norm.aestronglyMeasurable (ae_of_all _ fun x => by simpa only [norm_norm] using hC x))
    · intro k
      filter_upwards [hnn] with x hx
      rw [norm_mul]
      have hb := mul_le_mul_of_nonneg_left (normalized_log_bound hx k) (norm_nonneg (A x))
      change ‖A x‖ * ‖factor k * logShift (eps_PositivityIndicator k) (u x)‖ ≤ _
      rw [Real.norm_of_nonneg hx]
      linarith only [hb,mul_add (‖A x‖) 1 (u x),mul_one (‖A x‖)]
    · filter_upwards [hnn] with x hx using (normalized_log_limit hx).const_mul (A x)
  obtain ⟨C,hC⟩ := hψs.exists_bound_of_continuous hψ.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hlocal k : (∫ x in S, ‖G x‖/(u x+eps_PositivityIndicator k)) ≤ volume.real S+B := by
    let g x := ‖G x‖/(u x+eps_PositivityIndicator k)
    have hg : Measurable g := by dsimp [g]; fun_prop
    have hgp : Integrable (fun x => g x ^ p) := by
      apply ((energy_integrable (zero_lt_one.trans hp) hz.2.1).const_mul ((eps_PositivityIndicator k)^(-p))).mono' (hg.pow_const p).aestronglyMeasurable
      filter_upwards [hnn] with x hx
      have hgx : 0 ≤ g x := div_nonneg (norm_nonneg _) (add_nonneg hx (eps_pos_PositivityIndicator k).le)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hgx _)]
      change (‖G x‖/(u x+eps_PositivityIndicator k))^p ≤ (eps_PositivityIndicator k)^(-p)*‖G x‖^p
      rw [Real.div_rpow (norm_nonneg _) (add_nonneg hx (eps_pos_PositivityIndicator k).le),div_eq_mul_inv,
        ← Real.rpow_neg (add_nonneg hx (eps_pos_PositivityIndicator k).le),mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (eps_pos_PositivityIndicator k) (by linarith) (by linarith))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hOne : IntegrableOn (fun _ : Plane => (1:ℝ)) S := integrableOn_const hS.measure_lt_top.ne
    have hgn : 0 ≤ᵐ[volume.restrict S] g := ae_restrict_of_ae (hnn.mono fun x hx =>
      div_nonneg (norm_nonneg _) (add_nonneg hx (eps_pos_PositivityIndicator k).le))
    have hi := integral_mono_of_nonneg hgn (hOne.add hgp.integrableOn) (hgn.mono fun x hx => by
      change g x ≤ 1+(g x)^p
      rcases le_total (g x) 1 with h|h
      · linarith [Real.rpow_nonneg hx p]
      · have h' := Real.rpow_le_rpow_of_exponent_le h hp.le
        rw [Real.rpow_one] at h'
        linarith)
    change (∫ x in S, g x) ≤ ∫ x in S, (1+g x^p) at hi
    rw [integral_add hOne hgp.integrableOn,setIntegral_const,smul_eq_mul,mul_one] at hi
    exact hi.trans (add_le_add le_rfl (hB _ (eps_pos_PositivityIndicator k)))
  let Z (k : ℕ) (x : Plane) := ψ x*((deriv (logShift (eps_PositivityIndicator k)) (u x) • G x) n)
  have hbound k : ‖∫ x, Z k x‖ ≤ (C*‖n‖)*(volume.real S+B) := by
    have hinn : (∫ x, Z k x) = ∫ x in S, Z k x := (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [Z,image_eq_zero_of_notMem_tsupport hx])).symm
    rw [hinn]
    have hgI : IntegrableOn (fun x => ‖G x‖/(u x+eps_PositivityIndicator k)) S := by
      have hGi := hz.2.1.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp.le)
      apply ((hGi.integrableOn_isCompact hS).norm.div_const (eps_PositivityIndicator k)).mono' (hG.norm.div (hu.add measurable_const)).aestronglyMeasurable
      filter_upwards [ae_restrict_of_ae hnn] with x hx
      change ‖‖G x‖/(u x+eps_PositivityIndicator k)‖ ≤ ‖G x‖ / eps_PositivityIndicator k
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (add_nonneg hx (eps_pos_PositivityIndicator k).le))]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (eps_pos_PositivityIndicator k) (by linarith)
    calc
      _ ≤ ∫ x in S, ‖Z k x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in S, (C*‖n‖)*(‖G x‖/(u x+eps_PositivityIndicator k)) := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hgI.const_mul _)
        filter_upwards [ae_restrict_of_ae hnn] with x hx
        have hd := (logShift_formula (eps_pos_PositivityIndicator k) hx).2
        have hb := mul_le_mul (hC x) ((G x).le_opNorm n) (norm_nonneg _) hC0
        change ‖ψ x*(deriv (logShift (eps_PositivityIndicator k)) (u x) * G x n)‖ ≤ _
        rw [norm_mul,norm_mul,hd,Real.norm_of_nonneg (div_nonneg zero_le_one (add_nonneg hx (eps_pos_PositivityIndicator k).le))]
        have d := div_le_div_of_nonneg_right hb (add_nonneg hx (eps_pos_PositivityIndicator k).le)
        change ‖ψ x‖ * (1/(u x+eps_PositivityIndicator k)*‖G x n‖) ≤ (C*‖n‖)*(‖G x‖/(u x+eps_PositivityIndicator k))
        calc
          _ = (‖ψ x‖*‖G x n‖)/(u x+eps_PositivityIndicator k) := by ring
          _ ≤ (C*(‖G x‖*‖n‖))/(u x+eps_PositivityIndicator k) := d
          _ = _ := by ring
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hlocal _) (mul_nonneg hC0 (norm_nonneg _))
  have hzlim : Tendsto (fun k => ∫ x, A x*(factor k*Y k x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero (fun k => norm_nonneg _) (g := fun k => factor k*((C*‖n‖)*(volume.real S+B)))
    · intro k
      have heq : (∫ x, A x*(factor k*Y k x)) = -(factor k * ∫ x, Z k x) := by
        have hh : (∫ x, A x*Y k x) = -(∫ x, Z k x) := by
          have hw := hident k
          change (∫ x, Z k x) = -(∫ x, A x*Y k x) at hw
          linarith
        rw [show (∫ x, A x*(factor k*Y k x)) = factor k*(∫ x, A x*Y k x) from
          by rw [← integral_const_mul]; congr 1; funext x; ring,hh]; ring
      rw [heq,norm_neg,norm_mul,Real.norm_of_nonneg (show 0 ≤ factor k by dsimp [factor]; positivity)]
      exact mul_le_mul_of_nonneg_left (hbound k) (by dsimp [factor]; positivity)
    · simpa only [zero_mul] using factor_lim.mul_const ((C*‖n‖)*(volume.real S+B))
  exact tendsto_nhds_unique hlimA hzlim

end BlaschkeLebesgue.LogEstimate

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ContDiff Convolution

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.DistributionConstant

private lemma line_test_deriv {f w : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hw : Integrable w) (x v : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, f (x+s • v-y)*w y)
      (∫ y, fderiv ℝ f (x+t • v-y) v * w y) t := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hf.continuous
  have hDf := hf.continuous_fderiv (by simp)
  obtain ⟨D,hD⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hDf
  have hm (s : ℝ) : Continuous (fun y => f (x+s • v-y)) := hf.continuous.comp (continuous_const.sub continuous_id)
  have hdm (s : ℝ) : Continuous (fun y => fderiv ℝ f (x+s • v-y) v) :=
    (hDf.comp (continuous_const.sub continuous_id)).clm_apply continuous_const
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := t) univ_mem
    (F := fun s y => f (x+s • v-y)*w y) (F' := fun s y => fderiv ℝ f (x+s • v-y) v*w y)
    (Eventually.of_forall fun s => (hm s).aestronglyMeasurable.mul hw.1)
    (hw.bdd_mul (hm t).aestronglyMeasurable (ae_of_all _ fun y => hC _))
    ((hdm t).aestronglyMeasurable.mul hw.1) (bound := fun y => (D*‖v‖)*‖w y‖) ?_
    (hw.norm.const_mul _) ?_).2
  · filter_upwards with y
    intro s _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((fderiv ℝ f _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
  · filter_upwards with y
    intro s _
    have hline : HasDerivAt (fun b : ℝ => x+b • v-y) v s := by
      simpa only [one_smul,id_eq] using ((((hasDerivAt_id s).smul_const v).const_add x).sub_const y)
    exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline).mul_const (w y))

theorem ae_constant_of_test_derivative_zero {O : Set Plane} (hO : IsOpen O) (hconv : Convex ℝ O)
    {w : Plane → ℝ} (hw : Integrable w)
    (hD : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ O → ∀ v : Plane,
      (∫ z, fderiv ℝ ψ z v * w z) = 0) :
    ∃ c : ℝ, ∀ᵐ x, x ∈ O → w x = c := by
  rcases O.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,by simp⟩
  let b (k : ℕ) := 1/((k:ℝ)+1)
  have hb k : 0 < b k := by dsimp [b]; positivity
  let φ (k : ℕ) : ContDiffBump (0 : Plane) := ⟨b k/2,b k,half_pos (hb k),half_lt_self (hb k)⟩
  have hbr : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := (2:ℝ)) hbr
    (Eventually.of_forall (fun k => show b k ≤ 2*(b k/2) by linarith)) hw.locallyIntegrable
  obtain ⟨x,hx,hxl⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ((hO.measure_pos_iff volume).2 hne).ne'
    (ae_restrict_of_ae hlim)
  refine ⟨w x,?_⟩
  filter_upwards [hlim] with y hyl hy
  let v := y-x
  let ℓ (t : ℝ) := x+t • v
  let S := ℓ '' Icc (0:ℝ) 1
  have hℓ : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have hS : IsCompact S := isCompact_Icc.image hℓ
  have hSO : S ⊆ O := by
    rintro z ⟨t,ht,rfl⟩
    have h := hconv hx hy (a := 1-t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
    have he : ℓ t = (1-t) • x + t • y := by dsimp [ℓ,v]; module
    rwa [he]
  obtain ⟨δ,hδ,hδO⟩ := hS.exists_cthickening_subset_open hO hSO
  have hpair : ∀ᶠ k in atTop, TrialMollification.smooth (φ k) w y = TrialMollification.smooth (φ k) w x := by
    filter_upwards [hbr.eventually_lt_const hδ] with k hk
    let f := (φ k).normed volume
    let J (t : ℝ) := ∫ z, f (ℓ t-z)*w z
    have hJ (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt J 0 t := by
      have h := line_test_deriv ((φ k).contDiff_normed (μ := volume)) ((φ k).hasCompactSupport_normed (μ := volume)) hw x v t
      let ψ (z : Plane) := f (ℓ t-z)
      have hψ : ContDiff ℝ 1 ψ := (φ k).contDiff_normed.comp (contDiff_const.sub contDiff_id)
      have hψs : tsupport ψ ⊆ O := by
        have hsupp : tsupport ψ = (Homeomorph.subLeft (ℓ t)) ⁻¹' tsupport f :=
          tsupport_comp_eq_preimage f (Homeomorph.subLeft (ℓ t))
        rw [hsupp,show tsupport f = closedBall 0 (φ k).rOut from (φ k).tsupport_normed_eq]
        intro z hz
        have hd : dist z (ℓ t) ≤ (φ k).rOut := by
          change dist (ℓ t-z) 0 ≤ _ at hz
          rw [dist_zero_right] at hz
          rwa [dist_comm,dist_eq_norm]
        exact hδO (mem_cthickening_of_dist_le _ (ℓ t) δ S (mem_image_of_mem _ ht) (hd.trans hk.le))
      have hχD (z : Plane) : fderiv ℝ ψ z v = -(fderiv ℝ f (ℓ t-z) v) := by
        have hlinear := (hasFDerivAt_const (𝕜 := ℝ) (ℓ t) z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
        have hf := ((φ k).contDiff_normed (μ := volume) (n := 1)).differentiable (by simp) (ℓ t-z)
        have h := (hf.hasFDerivAt.comp z hlinear).fderiv
        change fderiv ℝ ψ z = _ at h
        rw [h]
        simp [f]
      have hzero := hD ψ hψ hψs v
      simp only [hχD,neg_mul,integral_neg,neg_eq_zero] at hzero
      change HasDerivAt J (∫ z, fderiv ℝ f (ℓ t-z) v*w z) t at h
      rwa [hzero] at h
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun t ht => hJ t (by simpa only [uIcc_of_le zero_le_one] using ht))
      (continuous_const.intervalIntegrable ..)
    have h01 : J 1=J 0 := sub_eq_zero.mp (by simpa using hd.symm)
    simpa [J,ℓ,v,TrialMollification.smooth,convolution_eq_swap,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using h01
  exact tendsto_nhds_unique (hyl.congr' hpair) hxl

end BlaschkeLebesgue.DistributionConstant

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.GroundStateConvexity

open BlaschkeLebesgue.DirectionalOrder BlaschkeLebesgue.LogEstimate

namespace BlaschkeLebesgue.GroundStatePositivity

lemma zero_off_interior {p : ℝ} (hp : 0 < p) {K : Set Plane} (hK : IsCompact K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) :
    ∀ᵐ x, x ∉ interior K → u x = 0 := by
  obtain ⟨hu,_,f,hf,ht,_⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have hfm i : MemLp (f i) (ENNReal.ofReal p) volume := (hf i).1.continuous.memLp_of_hasCompactSupport (hc i)
  obtain ⟨σ,_,hae⟩ := SymmetricMinimizers.exists_ae_subseq hp hfm hu ht
  filter_upwards [hae] with x hx hnot
  have hfx i : f i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot ((hf i).2 h))
  exact tendsto_nhds_unique hx (by simpa only [hfx] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ))))

theorem positive_ae_interior {p : ℝ} (hp : 1 < p) {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x) (hM : 0 < ∫ x, |u x|^p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p)) :
    ∀ᵐ x, x ∈ interior K → 0 < u x := by
  have hp0 := zero_lt_one.trans hp
  have hlambda : 0 ≤ firstEigenvalue K p :=
    nonneg_of_mul_nonneg_left (he ▸ integral_nonneg (f := fun x => ‖G x‖^p)
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) hM
  let w := positiveIndicator u
  have hzero := zero_off_interior hp0 hK hz
  have hwi : Integrable w := by
    have hm : Measurable w := Measurable.ite (measurableSet_lt measurable_const hu) measurable_const measurable_const
    have hI : IntegrableOn w K := by
      apply (integrableOn_const (C := (1:ℝ)) hK.measure_lt_top.ne).mono' hm.aestronglyMeasurable
      filter_upwards with x
      simp only [w,positiveIndicator]
      split <;> norm_num
    apply hI.integrable_of_ae_notMem_eq_zero
    filter_upwards [hzero] with x hx hh
    simp [w,positiveIndicator,hx (fun hx' => hh (interior_subset hx'))]
  obtain ⟨c,hc⟩ := DistributionConstant.ae_constant_of_test_derivative_zero isOpen_interior hconv.interior hwi
    (fun ψ hψ hs n => positiveIndicator_derivative_zero hp hK hz hu hG hnn hlambda he hψ hs n)
  have hc1 : c = 1 := by
    by_contra hne
    have hux : ∀ᵐ x, u x = 0 := by
      filter_upwards [hc,hzero,hnn] with x hx h0 hn
      by_cases hi : x ∈ interior K
      · by_contra hneq
        have hpos := lt_of_le_of_ne hn (Ne.symm hneq)
        exact hne (by simpa only [w,positiveIndicator,if_pos hpos] using (hx hi).symm)
      · exact h0 hi
    have hM0 : (∫ x, |u x|^p) = 0 := by
      rw [← integral_zero (α := Plane) (G := ℝ) (μ := volume)]
      apply integral_congr_ae
      filter_upwards [hux] with x hx using by simp [hx,Real.zero_rpow hp0.ne']
    exact hM.ne' hM0
  filter_upwards [hc] with x hx hi
  by_contra hnot
  simpa [w,positiveIndicator,hnot,hc1] using hx hi

theorem local_log_gradient_integrable {p : ℝ} (hp : 1 < p) {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0 ≤ u x) (hM : 0 < ∫ x, |u x|^p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p * (∫ x, |u x|^p))
    {S : Set Plane} (hS : IsCompact S) (hSK : S ⊆ interior K) :
    IntegrableOn (fun x => (‖G x‖/u x)^p) S := by
  let μ := (volume : Measure Plane).restrict S
  have hp0 := zero_lt_one.trans hp
  have hlambda : 0 ≤ firstEigenvalue K p :=
    nonneg_of_mul_nonneg_left (he ▸ integral_nonneg (f := fun x => ‖G x‖^p)
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) hM
  have hpos : ∀ᵐ x ∂μ, 0 < u x := by
    filter_upwards [ae_restrict_mem hS.measurableSet,ae_restrict_of_ae
      (positive_ae_interior hp hK hconv hz hu hG hnn hM he)] with x hx h using h (hSK hx)
  obtain ⟨B,hB⟩ := local_log_energy hp hK hz hu hG hnn hlambda he hS hSK
  let ε (k : ℕ) := 1/((k:ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεL : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F (k : ℕ) (x : Plane) := (‖G x‖/(u x+ε k))^p
  let f := fun x => (‖G x‖/u x)^p
  have hmF k : Measurable (F k) := by dsimp [F]; fun_prop
  have hmf : Measurable f := by dsimp [f]; fun_prop
  have hfi k : Integrable (F k) μ := by
    apply (((energy_integrable hp0 hz.2.1).const_mul ((ε k)^(-p))).integrableOn (s := S)).mono' (hmF k).aestronglyMeasurable
    filter_upwards [hpos] with x hx
    have ha := add_pos hx (hε k)
    change ‖(‖G x‖/(u x+ε k))^p‖ ≤ (ε k)^(-p)*‖G x‖^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) ha.le) _),
      Real.div_rpow (norm_nonneg _) ha.le,div_eq_mul_inv,← Real.rpow_neg ha.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (hε k) (by linarith) (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hfnn k : 0 ≤ᵐ[μ] F k := hpos.mono fun x hx => Real.rpow_nonneg (div_nonneg (norm_nonneg _) (add_pos hx (hε k)).le) _
  have hfl : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (f x)) := by
    filter_upwards [hpos] with x hx
    have hlim := (tendsto_const_nhds (x := ‖G x‖)).div (hεL.const_add (u x))
      (show u x + 0 ≠ 0 by simpa using hx.ne')
    simpa only [F,f,add_zero,Pi.div_apply] using hlim.rpow_const (p := p) (Or.inr hp0.le)
  have hL : (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun k => ‖F k x‖ₑ) atTop ∂μ := lintegral_congr_ae
        (hfl.mono fun x hx => hx.enorm.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le (fun k => (hmF k).enorm)
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop := by
        apply liminf_le_liminf (.of_forall fun k => ?_)
        rw [← ofReal_integral_norm_eq_lintegral_enorm (hfi k)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = ∫ x, F k x ∂μ := integral_congr_ae ((hfnn k).mono fun x hx => Real.norm_of_nonneg hx)
          _ ≤ _ := hB _ (hε k)
      _ = _ := liminf_const _
  exact ⟨hmf.aestronglyMeasurable,hL.trans_lt ENNReal.ofReal_lt_top⟩

end BlaschkeLebesgue.GroundStatePositivity

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.Polarization

open BlaschkeLebesgue.MixedBoundaryTests BlaschkeLebesgue.DirectionalOrder

namespace BlaschkeLebesgue.ShapeVariation

theorem ZeroTraceTrial.sub {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p)
    {u v : Plane → ℝ} {G H : Plane → Plane →L[ℝ] ℝ} (hu : ZeroTraceTrial K p u G)
    (hv : ZeroTraceTrial K p v H) : ZeroTraceTrial K p (u-v) (G-H) := by
  have he : (-1:ℝ) • H = -H := neg_one_smul ℝ H
  simpa only [he,neg_one_smul,←sub_eq_add_neg] using hu.add_smul hK hp hv (-1)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.GroundStateConvexity

open BlaschkeLebesgue.DirectionalOrder BlaschkeLebesgue.LogRegularization

namespace BlaschkeLebesgue.LogRatioRigidity

noncomputable def ratioTest (u v : Plane → ℝ) (x : Plane) :=
  Real.smoothTransition (Real.log (v x) - Real.log (u x))

private lemma slope_zero {s : ℝ} (hs : s ≤ 0) : deriv Real.smoothTransition s = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact .of_forall fun t => (Real.smoothTransition.zero_of_nonpos hs) ▸ Real.smoothTransition.nonneg t

private lemma slope_bound : ∃ C : ℝ≥0, ∀ s, ‖deriv Real.smoothTransition s‖ ≤ C := by
  have hd := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hc : HasCompactSupport (deriv Real.smoothTransition) := by
    apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (s := Icc (0:ℝ) 1)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change deriv Real.smoothTransition x ≠ 0 at hx
    refine ⟨le_of_not_gt (fun h => hx (slope_zero h.le)),le_of_not_gt (fun h => hx ?_)⟩
    apply IsLocalMax.deriv_eq_zero
    exact .of_forall fun t => (Real.smoothTransition.one_of_one_le h.le) ▸ Real.smoothTransition.le_one t
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd
  exact ⟨⟨C,(norm_nonneg _).trans (hC 0)⟩,hC⟩

private noncomputable def eps_LogRatioRigidity (k : ℕ) := 1/((k:ℝ)+1)

private lemma eps_pos_LogRatioRigidity (k : ℕ) : 0 < eps_LogRatioRigidity k := by dsimp [eps_LogRatioRigidity]; positivity

private lemma eps_lim_LogRatioRigidity : Tendsto eps_LogRatioRigidity atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private lemma logdiff_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun k => logShift (eps_LogRatioRigidity k) b - logShift (eps_LogRatioRigidity k) a) atTop (𝓝 (Real.log b - Real.log a)) := by
  have h (x : ℝ) (hx : 0 < x) := (Real.continuousAt_log hx.ne').tendsto.comp
    (show Tendsto (fun k => x+eps_LogRatioRigidity k) atTop (𝓝 x) by simpa only [add_zero] using eps_lim_LogRatioRigidity.const_add x)
  apply ((h b hb).sub (h a ha)).congr
  intro k
  rw [(logShift_formula (eps_pos_LogRatioRigidity _) hb.le).1,(logShift_formula (eps_pos_LogRatioRigidity _) ha.le).1]
  simp only [Function.comp_apply]
  ring

private lemma dir_bound (A : Plane →L[ℝ] ℝ) (n : Plane) {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    ‖(1/(t+d))*A n‖ ≤ ‖n‖*(‖A‖/t) := by
  rw [norm_mul,Real.norm_of_nonneg (one_div_pos.mpr (add_pos ht hd)).le]
  calc
    _ ≤ (1/t)*(‖A‖*‖n‖) := mul_le_mul (one_div_le_one_div_of_le ht (by linarith))
      (A.le_opNorm n) (norm_nonneg _) (one_div_pos.mpr ht).le
    _ = _ := by ring

private lemma dir_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : Plane →L[ℝ] ℝ)
    (h : a < b → a • B = b • A) (n : Plane) :
    Tendsto (fun k => deriv Real.smoothTransition (logShift (eps_LogRatioRigidity k) b - logShift (eps_LogRatioRigidity k) a) *
      (1/(b+eps_LogRatioRigidity k)*B n - 1/(a+eps_LogRatioRigidity k)*A n)) atTop (𝓝 0) := by
  have hrec (t : ℝ) (ht : 0 < t) : Tendsto (fun k => 1/(t+eps_LogRatioRigidity k)) atTop (𝓝 (1/t)) := by
    apply tendsto_const_nhds.div _ ht.ne'
    simpa only [add_zero] using eps_lim_LogRatioRigidity.const_add t
  have hc := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hl := ((hc.tendsto _).comp (logdiff_limit ha hb)).mul
    (((hrec b hb).mul_const (B n)).sub ((hrec a ha).mul_const (A n)))
  have hz : deriv Real.smoothTransition (Real.log b - Real.log a) * (1/b*B n-1/a*A n)=0 := by
    rcases lt_or_ge a b with hab|hab
    · have he := congrArg (fun L : Plane →L[ℝ] ℝ => L n) (h hab)
      change a*B n = b*A n at he
      have hh : 1/b*B n=1/a*A n := by
        field_simp
        linarith only [he]
      rw [hh,sub_self,mul_zero]
    · rw [slope_zero (sub_nonpos.mpr (Real.log_le_log hb hab)),zero_mul]
  rw [←hz]
  exact hl

private lemma bounded_ratio_integrable {K : Set Plane} (hK : IsCompact K) {u v : Plane → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hu0 : ∀ᵐ x, x∉K → u x=0)
    (hv0 : ∀ᵐ x, x∉K → v x=0) : Integrable (ratioTest u v) := by
  have hm : Measurable (ratioTest u v) := Real.smoothTransition.continuous.measurable.comp
    (hv.log.sub hu.log)
  have hI : IntegrableOn (ratioTest u v) K := by
    apply (integrableOn_const (C := (1:ℝ)) hK.measure_lt_top.ne).mono' hm.aestronglyMeasurable
    filter_upwards with x
    exact (Real.norm_of_nonneg (Real.smoothTransition.nonneg _)).le.trans (Real.smoothTransition.le_one _)
  apply hI.integrable_of_ae_notMem_eq_zero
  filter_upwards [hu0,hv0] with x hx hy ho
  simp [ratioTest,hx ho,hy ho]

theorem constant_of_picone {p : ℝ} (hp : 1 ≤ p) {K O : Set Plane} (hK : IsCompact K)
    (hOK : O ⊆ K) (hO : IsOpen O) (hcv : Convex ℝ O) {u v : Plane → ℝ}
    {G H : Plane → Plane →L[ℝ] ℝ} (hzu : ZeroTraceTrial K p u G) (hzv : ZeroTraceTrial K p v H)
    (hu : Measurable u) (hv : Measurable v) (hG : Measurable G) (hH : Measurable H)
    (hpos : ∀ᵐ x, x∈O → 0<u x ∧ 0<v x)
    (hi : ∀ S ⊆ O, IsCompact S → IntegrableOn (fun x => ‖G x‖/u x) S ∧
      IntegrableOn (fun x => ‖H x‖/v x) S)
    (he : ∀ᵐ x, x∈O → u x < v x → u x • H x = v x • G x) :
    ∃ c : ℝ, ∀ᵐ x, x∈O → ratioTest u v x=c := by
  have hp0 := zero_lt_one.trans_le hp
  have ho {w : Plane → ℝ} {A : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p w A) :
      ∀ᵐ x, x∉K → w x=0 := (GroundStatePositivity.zero_off_interior hp0 hK hz).mono
        (fun _ h hn => h (fun hh => hn (interior_subset hh)))
  apply DistributionConstant.ae_constant_of_test_derivative_zero hO hcv
    (bounded_ratio_integrable hK hu hv (ho hzu) (ho hzv))
  intro ψ hψ hs n
  let S := tsupport ψ
  have hS : IsCompact S := hK.of_isClosed_subset (isClosed_tsupport _) (hs.trans hOK)
  have hcψ : HasCompactSupport ψ := hS
  have hPs : ∀ᵐ x ∂volume.restrict S, 0<u x ∧ 0<v x :=
    (ae_restrict_of_ae hpos).and (ae_restrict_mem hS.measurableSet) |>.mono
      (fun _ h => h.1 (hs h.2))
  let A (x : Plane) := fderiv ℝ ψ x n
  have hA : Continuous A := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hAc : HasCompactSupport A := hcψ.fderiv_apply ℝ n
  have hA0 {x : Plane} (hx : x∉S) : A x=0 := by
    change fderiv ℝ ψ x n=0
    rw [fderiv_of_notMem_tsupport ℝ hx]
    rfl
  obtain ⟨B,hB⟩ := slope_bound
  let χ := Real.smoothTransition
  let T (k : ℕ) (x : Plane) := logShift (eps_LogRatioRigidity k) (v x)-logShift (eps_LogRatioRigidity k) (u x)
  have hmT k : Measurable (T k) :=
    let h := (logShift_smooth (eps_pos_LogRatioRigidity k)).continuous.measurable
    (h.comp hv).sub (h.comp hu)
  have hh {w : Plane → ℝ} {J : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p w J) (k : ℕ) :=
    hz.smooth_comp hK hp (logShift_smooth (eps_pos_LogRatioRigidity k)) (logShift_zero (eps_pos_LogRatioRigidity k))
      (C := ⟨1/(eps_LogRatioRigidity k/2),by have := eps_pos_LogRatioRigidity k; positivity⟩) (logShift_deriv_bound (eps_pos_LogRatioRigidity k))
  let Q (k : ℕ) (x : Plane) := ψ x*(deriv χ (T k x)*
    (1/(v x+eps_LogRatioRigidity k)*H x n - 1/(u x+eps_LogRatioRigidity k)*G x n))
  have hχc : Continuous χ := Real.smoothTransition.continuous
  have hdχ : Continuous (deriv χ) := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hident (k : ℕ) : (∫ x in S, Q k x) = -(∫ x in S, A x* χ (T k x)) := by
    have hw := ((hh hzv k).sub hK hp (hh hzu k)).smooth_comp hK hp Real.smoothTransition.contDiff
      Real.smoothTransition.zero hB
    have hid := weak_integration_by_parts hp hK hw hψ hcψ n
    let W (x : Plane) := ψ x*(deriv χ (T k x)*
      (deriv (logShift (eps_LogRatioRigidity k)) (v x)*H x n - deriv (logShift (eps_LogRatioRigidity k)) (u x)*G x n))
    change (∫ x, W x) = -(∫ x, A x*χ (T k x)) at hid
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
          (fun x hx => show W x=0 by simp [W,image_eq_zero_of_notMem_tsupport hx]),
        ←setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
          (fun x hx => show A x*χ (T k x)=0 by rw [hA0 hx,zero_mul])] at hid
    refine Eq.trans (integral_congr_ae ?_) hid
    filter_upwards [hPs] with x hx
    simp only [Q,W,(logShift_formula (eps_pos_LogRatioRigidity k) hx.1.le).2,(logShift_formula (eps_pos_LogRatioRigidity k) hx.2.le).2]
  have hlimA : Tendsto (fun k => ∫ x in S, A x*χ (T k x)) atTop
      (𝓝 (∫ x in S, A x*ratioTest u v x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖A x‖)
    · exact fun k => (hA.measurable.mul (hχc.measurable.comp (hmT k))).aestronglyMeasurable
    · exact (hA.integrable_of_hasCompactSupport hAc).norm.integrableOn
    · intro k
      filter_upwards with x
      rw [norm_mul,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [hPs] with x hx
      exact ((hχc.tendsto _).comp (logdiff_limit hx.1 hx.2)).const_mul (A x)
  obtain ⟨C,hC⟩ := hcψ.exists_bound_of_continuous hψ.continuous
  have hC0 := (norm_nonneg _).trans (hC 0)
  have hQB : Tendsto (fun k => ∫ x in S, Q k x) atTop (𝓝 0) := by
    have hEv (g : Plane → Plane →L[ℝ] ℝ) (hg : Measurable g) : Measurable (fun x => g x n) :=
      (ContinuousLinearMap.apply ℝ ℝ n).continuous.measurable.comp hg
    have hL := hi S hs hS
    have ht := tendsto_integral_of_dominated_convergence
      (fun x => (C*B)*‖n‖*(‖H x‖/v x+‖G x‖/u x)) (F := Q) (f := fun _ => (0:ℝ)) (μ := volume.restrict S)
      (fun k => (hψ.continuous.measurable.mul ((hdχ.measurable.comp (hmT k)).mul
        (((measurable_const.div (hv.add measurable_const)).mul (hEv H hH)).sub
          ((measurable_const.div (hu.add measurable_const)).mul (hEv G hG))))).aestronglyMeasurable)
      ((hL.2.add hL.1).const_mul _) (fun k => ?_) ?_
    · simpa only [integral_zero] using ht
    · filter_upwards [hPs] with x hx
      change ‖ψ x*(deriv χ (T k x)*_)‖ ≤ _
      rw [norm_mul,norm_mul,←mul_assoc]
      have hb := (norm_sub_le _ _).trans (add_le_add (dir_bound (H x) n hx.2 (eps_pos_LogRatioRigidity k))
        (dir_bound (G x) n hx.1 (eps_pos_LogRatioRigidity k)))
      exact (mul_le_mul (mul_le_mul (hC x) (hB _) (norm_nonneg _) hC0) hb (norm_nonneg _)
        (mul_nonneg hC0 B.coe_nonneg)).trans_eq (by ring)
    · filter_upwards [hPs,ae_restrict_mem hS.measurableSet,ae_restrict_of_ae he] with x hx hxs hh'
      simpa only [mul_zero] using (dir_limit hx.1 hx.2 (G x) (H x) (hh' (hs hxs)) n).const_mul (ψ x)
  have hval := tendsto_nhds_unique (hQB.congr hident) hlimA.neg
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (fun x hx => show A x*ratioTest u v x=0 by rw [hA0 hx,zero_mul])]
  change (∫ x in S, A x*ratioTest u v x)=0
  linarith

end BlaschkeLebesgue.LogRatioRigidity

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.Caps

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

def fullRegion : Set Plane := {x | 0<D.X 0 x ∧ 0<D.X 1 x} ∩ ball D.c 1

theorem fullRegion_open : IsOpen D.fullRegion :=
  ((isOpen_lt continuous_const (D.smooth_X 0).continuous).inter
    (isOpen_lt continuous_const (D.smooth_X 1).continuous)).inter isOpen_ball

private theorem bary_X {s t : ℝ} (hst : s+t=1) (x y : Plane) (i : Fin 2) :
    D.X i (s • x+t • y) = s*D.X i x+t*D.X i y := by
  have he : s • x+t • y-D.q=s • (x-D.q)+t • (y-D.q) := by
    calc
      _ = s • x+t • y-(s+t) • D.q := by rw [hst,one_smul]
      _ = _ := by rw [add_smul,smul_sub,smul_sub]; abel
  simp only [X,he,map_add,map_smul,smul_eq_mul]

theorem fullRegion_convex : Convex ℝ D.fullRegion := by
  apply Convex.inter _ (convex_ball _ _)
  intro x hx y hy s t hs ht hst
  have hp (i : Fin 2) (hx : 0<D.X i x) (hy : 0<D.X i y) : 0<D.X i (s • x+t • y) := by
    rw [D.bary_X hst]
    rcases hs.eq_or_lt with he|h
    · have ht1 : t=1 := by linarith
      simp [←he,ht1,hy]
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg ht hy.le)
  exact ⟨hp 0 hx.1 hy.1,hp 1 hx.2 hy.2⟩

theorem region_convex (i : Fin 2) : Convex ℝ (D.region i) := by
  apply Convex.inter _ (convex_ball _ _)
  intro x hx y hy s t hs ht hst
  change (0 < D.X i _ ∧ D.X i _ < D.X (1-i) _)
  rw [D.bary_X hst,D.bary_X hst]
  change (0 < D.X i x ∧ D.X i x < D.X (1-i) x) at hx
  change (0 < D.X i y ∧ D.X i y < D.X (1-i) y) at hy
  rcases hs.eq_or_lt with he|h
  · have ht1 : t=1 := by linarith
    simpa only [←he,ht1,zero_mul,one_mul,zero_add] using hy
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos h hx.1) (mul_nonneg ht hy.1.le),
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 h) (mul_le_mul_of_nonneg_left hy.2.le ht)⟩

theorem region_subset_full : D.region 0 ⊆ D.fullRegion :=
  fun _ hx => ⟨⟨hx.1.1,hx.1.1.trans hx.1.2⟩,hx.2⟩

theorem fullRegion_interior : D.fullRegion ⊆ interior K := fun x hx =>
  D.cone_inside ⟨⟨_,_,hx.1.1.le,hx.1.2.le,coord_expansion D.independent x⟩,hx.2⟩

theorem reflects_full : MapsTo D.E D.fullRegion D.fullRegion := by
  intro x hx
  have hc := coeff_reflection D.independent D.fixed_q x
  change D.X 0 (D.E x)=D.X 1 x ∧ D.X 1 (D.E x)=D.X 0 x at hc
  exact ⟨⟨hc.1 ▸ hx.1.2,hc.2 ▸ hx.1.1⟩,(D.disk_reflected x).mpr hx.2⟩

theorem full_split {x : Plane} (hx : x∈D.fullRegion) :
    x∈D.region 0 ∨ D.E x∈D.region 0 ∨ D.E x=x := by
  rcases lt_trichotomy (D.X 0 x) (D.X 1 x) with h|h|h
  · exact Or.inl ⟨⟨hx.1.1,h⟩,hx.2⟩
  · exact Or.inr (Or.inr (coeff_equal_fixed D.independent D.fixed_q h))
  · apply Or.inr (Or.inl _)
    exact (D.reflected_region 1 x).mpr ⟨⟨hx.1.2,h⟩,hx.2⟩

private lemma extend_trial {p : ℝ} {L : Set Plane} (hs : K ⊆ L) {u : Plane → ℝ}
    {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G) : ZeroTraceTrial L p u G := by
  obtain ⟨hm,hG,f,hf,h1,h2⟩ := hz
  exact ⟨hm,hG,f,fun i => ⟨(hf i).1,(hf i).2.trans (interior_mono hs)⟩,h1,h2⟩

theorem reflected_trial (hK : IsCompact K) {p : ℝ} {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ}
    (hz : ZeroTraceTrial K p u G) : ZeroTraceTrial (D.E ⁻¹' K) p (u ∘ D.E) (reflectedG D.E G) := by
  obtain ⟨hm,hg,f,hf,hu,hG⟩ := hz
  have hc i : HasCompactSupport (f i) := hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.trans interior_subset)
  have hv := Strong.rigid (e := D.E) (show Strong p f u from
    ⟨fun i => (hf i).1.continuous.memLp_of_hasCompactSupport (hc i),hm,hu⟩)
  have hgrad := strong_reflectedG (e := D.E) (show Strong p (fun i => fderiv ℝ (f i)) G from
    ⟨fun i => ((hf i).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc i).fderiv ℝ),hg,hG⟩)
  have hd i : fderiv ℝ (f i ∘ D.E)=reflectedG D.E (fderiv ℝ (f i)) := by
    funext x
    exact (((hf i).1.differentiable (by simp) _).hasFDerivAt.comp x D.E.toAffineIsometry.toContinuousAffineMap.hasFDerivAt).fderiv
  refine ⟨hv.mem,hgrad.mem,fun i => f i ∘ D.E,fun i => ⟨(hf i).1.comp D.E.toAffineIsometry.toContinuousAffineMap.contDiff,?_⟩,hv.lim,?_⟩
  · change tsupport (f i ∘ D.E.toHomeomorph) ⊆ interior (D.E.toHomeomorph ⁻¹' K)
    rw [tsupport_comp_eq_preimage,←D.E.toHomeomorph.preimage_interior]
    exact preimage_mono (hf i).2
  · simpa only [hd] using hgrad.lim

theorem paired_trials (hK : IsCompact K) {p : ℝ} {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ}
    (hz : ZeroTraceTrial K p u G) :
    let J := K ∪ D.E ⁻¹' K
    IsCompact J ∧ ZeroTraceTrial J p u G ∧ ZeroTraceTrial J p (u ∘ D.E) (reflectedG D.E G) :=
  ⟨hK.union (D.E.toHomeomorph.isCompact_preimage.mpr hK),
   extend_trial subset_union_left hz,extend_trial subset_union_right (D.reflected_trial hK hz)⟩

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter Function MeasureTheory Metric Topology

open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells

open BlaschkeLebesgue.CircleReflection BlaschkeLebesgue.Caps BlaschkeLebesgue.LogRatioRigidity

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

private lemma local_log_L1 {p : ℝ} (hp : 1<p) (hK : IsCompact K) (hc : Convex ℝ K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0≤u x) (hm : 0<∫ x, |u x|^p)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    {S : Set Plane} (hS : IsCompact S) (hs : S ⊆ interior K) :
    IntegrableOn (fun x => ‖G x‖/u x) S := by
  have h := GroundStatePositivity.local_log_gradient_integrable hp hK hc hz hu hG hnn hm he hS hs
  have hone : IntegrableOn (fun _ : Plane => (1:ℝ)) S := integrableOn_const hS.measure_lt_top.ne
  apply (hone.add h).mono' (hG.norm.div hu).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hnn] with x hx
  let z := ‖G x‖/u x
  have h0 : 0≤z := div_nonneg (norm_nonneg _) hx
  change ‖z‖≤1+z^p
  rw [Real.norm_of_nonneg h0]
  rcases le_total z 1 with hl|hl
  · linarith [Real.rpow_nonneg h0 p]
  · have hh := Real.rpow_le_rpow_of_exponent_le hl hp.le
    rw [Real.rpow_one] at hh
    linarith

private lemma test_zero_iff {u v : Plane→ℝ} {x : Plane} (h : 0<u x ∧ 0<v x) :
    ratioTest u v x=0 ↔ v x≤u x := by
  rw [ratioTest,Real.smoothTransition.zero_iff_nonpos,sub_nonpos,Real.log_le_log_iff h.2 h.1]

theorem ground_state_order_of_picone {p : ℝ} (hp : 1<p) (hK : IsCompact K) (hc : Convex ℝ K)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hG : Measurable G) (hnn : ∀ᵐ x, 0≤u x) (hm : 0<∫ x, |u x|^p)
    (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hPic : ∀ᵐ x, x∈D.region 0 → u x<u (D.E x) →
      u x • reflectedG D.E G x=u (D.E x) • G x) :
    ∀ᵐ x, x∈D.region 0 → u (D.E x)≤u x := by
  let W := D.fullRegion
  let F := D.region 0
  let v := u ∘ D.E
  let H := reflectedG D.E G
  obtain ⟨hJ,huJ,hvJ⟩ := D.paired_trials hK hz
  have hv : Measurable v := hu.comp D.E.continuous.measurable
  have hH : Measurable H :=
    ((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip D.E.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap).continuous.measurable.comp
      (hG.comp D.E.continuous.measurable)
  have hpos := GroundStatePositivity.positive_ae_interior hp hK hc hz hu hG hnn hm he
  have hmap := (rigid_measurePreserving D.E).quasiMeasurePreserving.tendsto_ae
  have hpW : ∀ᵐ x, x∈W → 0<u x ∧ 0<v x := by
    filter_upwards [hpos,hmap.eventually hpos] with x hx hy h
    exact ⟨hx (D.fullRegion_interior h),hy (D.fullRegion_interior (D.reflects_full h))⟩
  have hL {S : Set Plane} (hS : IsCompact S) (hs : S⊆W) :
      IntegrableOn (fun x => ‖G x‖/u x) S ∧ IntegrableOn (fun x => ‖H x‖/v x) S := by
    have hi {T : Set Plane} (hT : IsCompact T) (ht : T ⊆ interior K) := local_log_L1 hp hK hc hz hu hG hnn hm he hT ht
    refine ⟨hi hS (hs.trans D.fullRegion_interior),?_⟩
    have hR := (rigid_measurePreserving D.E).restrict_image_emb D.E.toHomeomorph.measurableEmbedding S
    have hi' := hi (hS.image D.E.continuous) (image_subset_iff.mpr
      (fun _ hx => D.fullRegion_interior (D.reflects_full (hs hx))))
    have hh := hR.integrable_comp_of_integrable hi'
    have hn (x : Plane) : ‖H x‖=‖G (D.E x)‖ :=
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _
    change Integrable (fun x => ‖H x‖/v x) (volume.restrict S)
    simp_rw [hn]
    exact hh
  have hconst {O : Set Plane} (hO : IsOpen O) (hcv : Convex ℝ O) (hs : O⊆W)
      (hEq : ∀ᵐ x, x∈O → u x<v x → u x • H x=v x • G x) :
      ∃ c : ℝ, ∀ᵐ x, x∈O → ratioTest u v x=c :=
    constant_of_picone hp.le hJ (hs.trans (D.fullRegion_interior.trans (interior_subset.trans subset_union_left)))
      hO hcv huJ hvJ hu hv hG hH (hpW.mono fun _ h hx => h (hs hx))
      (fun _ hS hS' => hL hS' (hS.trans hs)) hEq
  obtain ⟨c,hcF⟩ := hconst (D.open_region 0) (D.region_convex 0) D.region_subset_full hPic
  by_cases h0 : c=0
  · filter_upwards [hcF,hpW] with x hx hy h
    exact (test_zero_iff (hy (D.region_subset_full h))).mp ((hx h).trans h0)
  have hstrict : ∀ᵐ x, x∈F → u x<v x := by
    filter_upwards [hcF,hpW] with x hx hy h
    exact lt_of_not_ge (fun hn => h0 ((hx h).symm.trans ((test_zero_iff (hy (D.region_subset_full h))).mpr hn)))
  have hInv (x : Plane) : D.E (D.E x)=x := bisect_involutive _ _ x
  have hEqW : ∀ᵐ x, x∈W → u x<v x → u x • H x=v x • G x := by
    filter_upwards [hPic,hmap.eventually hstrict] with x hx hy hw hlt
    rcases D.full_split hw with h|h|h
    · exact hx h hlt
    · have hback := hy h
      change u (D.E x)<u (D.E (D.E x)) at hback
      rw [hInv] at hback
      exact False.elim ((not_lt_of_ge hlt.le) hback)
    · change u x<u (D.E x) at hlt
      exact False.elim ((lt_irrefl _) (h ▸ hlt))
  obtain ⟨d,hd⟩ := hconst D.fullRegion_open D.fullRegion_convex (Subset.rfl) hEqW
  filter_upwards [hd,hmap.eventually hd,hpW,hmap.eventually hpW,hstrict] with x hx hr hp1 hp2 h hF
  have hw := D.region_subset_full hF
  have hw' := D.reflects_full hw
  have heq : ratioTest u v (D.E x)=0 := by
    apply (test_zero_iff (hp2 hw')).mpr
    change u (D.E (D.E x))≤u (D.E x)
    rw [hInv]
    exact (h hF).le
  exact (test_zero_iff (hp1 hw)).mp ((hx hw).trans ((hr hw').symm.trans heq))

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244

namespace BlaschkeLebesgue.ShapeVariation

theorem smooth_exponent_gain {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      eLpNorm f (ENNReal.ofReal (2*p)) volume ≤ C*eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume := by
  have hp0 := zero_lt_one.trans hp
  let a : ℝ≥0 := ⟨2*p/(p+1),by positivity⟩
  let b : ℝ≥0 := ⟨2*p,by positivity⟩
  have ha : 1 ≤ a := by
    change 1 ≤ 2*p/(p+1)
    rw [le_div_iff₀ (by positivity)]; linarith
  have ha2 : a < Module.finrank ℝ Plane := by
    rw [finrank_euclideanSpace_fin]
    change 2*p/(p+1) < 2
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hab : (a:ℝ)⁻¹-(Module.finrank ℝ Plane:ℝ)⁻¹ ≤ (b:ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    change (2*p/(p+1))⁻¹-(2:ℝ)⁻¹ ≤ (2*p)⁻¹
    apply le_of_eq
    field_simp
    ring
  have hap : (a:ℝ) ≤ p := by
    change 2*p/(p+1) ≤ p
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp.le)]
  let t := 1/(a:ℝ)-1/p
  have ht : 0 ≤ t := sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast zero_lt_one.trans_le ha) hap)
  let W : ℝ≥0∞ := volume K ^ t
  have hW : W ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ht hK.measure_lt_top.ne
  let C : ℝ≥0∞ := eLpNormLESNormFDerivOfLeConst ℝ volume K a b
  refine ⟨C*W,ENNReal.mul_ne_top ENNReal.coe_ne_top hW,fun f hf hs => ?_⟩
  have hi := eLpNorm_le_eLpNorm_fderiv_of_le volume (hf.of_le (by simp)) (subset_closure.trans hs)
    ha ha2 hab hK.isBounded
  have hs' : support (fderiv ℝ f) ⊆ K := subset_closure.trans ((tsupport_fderiv_subset ℝ).trans hs)
  have haeq : (a:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hap
  have hD := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) haeq
    ((hf.continuous_fderiv (by simp)).aestronglyMeasurable)
  rw [eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ f) (s := K) (μ := volume) (p := (a:ℝ≥0∞)) hs',
    eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ f) (s := K) (μ := volume) (p := ENNReal.ofReal p) hs',
    Measure.restrict_apply_univ,ENNReal.coe_toReal,ENNReal.toReal_ofReal hp0.le] at hD
  calc
    _ = eLpNorm f (b:ℝ≥0∞) volume := by rw [show 2*p = (b:ℝ) from rfl,ENNReal.ofReal_coe_nnreal]
    _ ≤ C*eLpNorm (fderiv ℝ f) (a:ℝ≥0∞) volume := hi
    _ ≤ C*(eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume*W) := mul_le_mul_right hD _
    _ = _ := by ac_rfl

theorem zeroTrace_exponent_gain {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ), ZeroTraceTrial K p u G →
      eLpNorm u (ENNReal.ofReal (2*p)) volume ≤ C*eLpNorm G (ENNReal.ofReal p) volume := by
  have hp0 := zero_lt_one.trans hp
  have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨C,hC,h⟩ := smooth_exponent_gain hK hp
  refine ⟨C,hC,fun u G hz => ?_⟩
  obtain ⟨hm,hG,f,hf,hfl,hgl⟩ := hz
  have hc (n : ℕ) : HasCompactSupport (f n) := hK.of_isClosed_subset (isClosed_tsupport _)
    ((hf n).2.trans interior_subset)
  have hfm (n : ℕ) : MemLp (f n) (ENNReal.ofReal p) volume :=
    (hf n).1.continuous.memLp_of_hasCompactSupport (hc n)
  obtain ⟨σ,hσ,ht⟩ := SymmetricMinimizers.exists_ae_subseq hp0 hfm hm hfl
  have hgm (n : ℕ) : MemLp (fderiv ℝ (f n)) (ENNReal.ofReal p) volume :=
    ((hf n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hc n).fderiv ℝ)
  have hnorm : Tendsto (fun n => lpNorm (fderiv ℝ (f n)) (ENNReal.ofReal p) volume)
      atTop (𝓝 (lpNorm G (ENNReal.ofReal p) volume)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ hgl
    intro n
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub (f := G) (hgm n) hq]
    · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := fderiv ℝ (f n)) hG hq]
  have helim : Tendsto (fun n => eLpNorm (fderiv ℝ (f n)) (ENNReal.ofReal p) volume) atTop
      (𝓝 (eLpNorm G (ENNReal.ofReal p) volume)) := by
    have hconv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
    rw [←toReal_eLpNorm hG.1,ENNReal.ofReal_toReal hG.eLpNorm_ne_top] at hconv
    exact hconv.congr fun n => by
      change ENNReal.ofReal (lpNorm _ _ _) = _
      rw [←toReal_eLpNorm (hgm n).1,ENNReal.ofReal_toReal (hgm n).eLpNorm_ne_top]
  have hleft := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal (2*p)) (μ := volume)
    (fun n => (hfm (σ n)).1) u ht
  apply hleft.trans
  have hbound := liminf_le_liminf (f := atTop) (Eventually.of_forall fun n => h (f (σ n)) (hf _).1 ((hf _).2.trans interior_subset))
  apply hbound.trans
  exact le_of_eq ((ENNReal.Tendsto.const_mul (helim.comp hσ.tendsto_atTop) (Or.inr hC)).liminf_eq)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.ShapeVariation

private theorem power_two {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a) :
    a^(p-2)*a^2 = a^p := by
  obtain rfl | hpos := ha.eq_or_lt
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  rw [←Real.rpow_two,←Real.rpow_add hpos]
  congr 1
  ring

theorem ground_scalar_identity {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^p))
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0) {C : ℝ≥0} (hb : ∀ t, ‖deriv F t‖ ≤ C) :
    (∫ x, deriv F (u x)*‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^(p-2)*(u x*F (u x))) := by
  have h := ground_state_weak_equation hK hp hz (hz.smooth_comp hK hp.le hF h0 hb) hu
    (hF.continuous.measurable.comp hu) hg (((hF.continuous_deriv (by simp)).measurable.comp hu).smul hg) he
  simp only [comp_apply] at h
  convert h using 1
  apply integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
  linarith only [mul_assoc (‖G x‖^(p-2)) (deriv F (u x)) (‖G x‖^2),
    show ‖G x‖^(p-2)*(deriv F (u x)*‖G x‖^2) = deriv F (u x)*‖G x‖^p by
      rw [mul_left_comm,power_two hp (norm_nonneg _)]]

noncomputable def tailMass (p k : ℝ) (u : Plane → ℝ) : ℝ :=
  ∫ x in {x | k < u x}, ‖u x‖^p

theorem tail_energy {K : Set Plane} (hK : IsCompact K) {p k ε : ℝ} (hp : 1 < p) (hk : 0 ≤ k) (hε : 0 < ε)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hn : ∀ᵐ x, 0 ≤ u x) (hlam : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^p)) :
    (∫ x, ‖rise ε (u x-k) • G x‖^p) ≤ firstEigenvalue K p*tailMass p k u := by
  let F (t : ℝ) := clip ε (t-k)
  let a (x : Plane) := rise ε (u x-k)
  have hD (t : ℝ) : deriv F t = rise ε (t-k) := by
    simpa only [F,Function.comp_def,id_eq,mul_one] using ((clip_deriv ε (t-k)).comp t ((hasDerivAt_id t).sub_const k)).deriv
  have hF : ContDiff ℝ ∞ F := (smooth_clip ε).comp (contDiff_id.sub contDiff_const)
  have h0 : F 0 = 0 := clip_zero hε (by linarith)
  have hpos (t : ℝ) : 0 ≤ rise ε t := Real.smoothTransition.nonneg _
  have hle (t : ℝ) : rise ε t ≤ 1 := Real.smoothTransition.le_one _
  have hb (t : ℝ) : ‖deriv F t‖ ≤ (1:ℝ≥0) := by rw [hD,Real.norm_of_nonneg (hpos _)]; exact hle _
  have hEq := ground_scalar_identity hK hp hz hu hg he hF h0 hb
  simp only [hD] at hEq
  let E (x : Plane) := ‖G x‖^p
  let T := {x | k < u x}
  let B (x : Plane) := |u x|^(p-2)*(u x*F (u x))
  have hT : MeasurableSet T := measurableSet_lt measurable_const hu
  have hint := energy_integrable (zero_lt_one.trans hp) hz.2.1
  have hmi := energy_integrable (zero_lt_one.trans hp) hz.1
  have hm : Measurable a := (smooth_rise ε).continuous.measurable.comp (hu.sub measurable_const)
  have hme : Integrable (fun x => a x*E x) := hint.bdd_mul hm.aestronglyMeasurable
    (.of_forall fun x => by change ‖rise ε (u x-k)‖ ≤ 1; rw [Real.norm_of_nonneg (hpos _)]; exact hle _)
  have hbound (t : ℝ) (ht : 0 ≤ t) : 0 ≤ |t|^(p-2)*(t*F t) ∧
      |t|^(p-2)*(t*F t) ≤ (if k<t then ‖t‖^p else 0) := by
    have h := clip_bounds hε (t-k)
    refine ⟨mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg ht h.1),?_⟩
    by_cases hx : k<t
    · rw [if_pos hx,abs_of_nonneg ht,Real.norm_of_nonneg ht,←power_two hp ht,sq]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht _)
      apply mul_le_mul_of_nonneg_left _ ht
      exact h.2.1.trans (max_le ht (sub_le_self _ hk))
    · simp only [F,clip_zero hε (show t-k ≤ ε by linarith [le_of_not_gt hx]),mul_zero,if_neg hx,le_refl]
  have hBind := hmi.indicator hT
  have hB : Integrable B := hBind.mono' (((hu.abs.pow_const _).mul (hu.mul (hF.continuous.measurable.comp hu))).aestronglyMeasurable) (by
    filter_upwards [hn] with x hx
    rw [Real.norm_of_nonneg (hbound _ hx).1]
    exact (hbound _ hx).2)
  have hi : Integrable (fun x => ‖a x • G x‖^p) := hme.mono'
    (((hm.smul hg).norm.pow_const p).aestronglyMeasurable)
    (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),norm_smul,
        Real.norm_of_nonneg (hpos _),Real.mul_rpow (hpos _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one (hpos _) (hle _) hp.le) (Real.rpow_nonneg (norm_nonneg _) _))
  calc
    _ ≤ ∫ x, a x*E x := integral_mono hi hme fun x => by
      rw [norm_smul,Real.norm_of_nonneg (hpos _),Real.mul_rpow (hpos _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one (hpos _) (hle _) hp.le) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = firstEigenvalue K p*(∫ x, B x) := hEq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hlam
      rw [tailMass,←integral_indicator hT]
      exact integral_mono_ae hB hBind (hn.mono fun x hx => (hbound _ hx).2)

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.ShapeVariation

theorem truncation_gain {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hn : ∀ᵐ x, 0 ≤ u x) (hlam : 0 ≤ firstEigenvalue K p)
    (he : (∫ x, ‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^p)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℝ, 0 ≤ k →
      let w := fun x => max 0 (u x-k)
      MemLp w (ENNReal.ofReal (2*p)) volume ∧ energy (2*p) volume w ≤ (B*tailMass p k u)^2 := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨C,hC,hSob⟩ := zeroTrace_exponent_gain hK hp
  refine ⟨C.toReal^p*firstEigenvalue K p,mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hlam,
    fun k hk => ?_⟩
  let A := firstEigenvalue K p*tailMass p k u
  have hA : 0 ≤ A := mul_nonneg hlam (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
  let L := A^p⁻¹
  have hL : 0 ≤ L := Real.rpow_nonneg hA _
  have hLp : L^p = A := by
    rw [show L = A^p⁻¹ from rfl,←Real.rpow_mul hA,inv_mul_cancel₀ hp0.ne',Real.rpow_one]
  let ε (j : ℕ) := 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  let v (j : ℕ) (x : Plane) := clip (ε j) (u x-k)
  let w (x : Plane) := max 0 (u x-k)
  have hwm : Measurable w := measurable_const.max (hu.sub measurable_const)
  have hvm (j : ℕ) : Measurable (v j) := (smooth_clip _).continuous.measurable.comp (hu.sub measurable_const)
  have bound (j : ℕ) : eLpNorm (v j) (ENNReal.ofReal (2*p)) volume ≤ C*ENNReal.ofReal L := by
    let F (t : ℝ) := clip (ε j) (t-k)
    let H (x : Plane) := rise (ε j) (u x-k) • G x
    have hD (t : ℝ) : deriv F t = rise (ε j) (t-k) := by
      simpa only [F,Function.comp_def,id_eq,mul_one] using
        ((clip_deriv (ε j) (t-k)).comp t ((hasDerivAt_id t).sub_const k)).deriv
    have hs : ContDiff ℝ ∞ F := (smooth_clip _).comp (contDiff_id.sub contDiff_const)
    have h0 : F 0=0 := clip_zero (hε j) (by linarith [hε j])
    have hb (t : ℝ) : ‖deriv F t‖ ≤ (1:ℝ≥0) := by
      rw [hD,rise,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have hv : ZeroTraceTrial K p (v j) H := by
      simpa only [hD,Function.comp_def,F,v,H] using hz.smooth_comp hK hp.le hs h0 hb
    have hH : lpNorm H (ENNReal.ofReal p) volume ≤ L := by
      apply (Real.rpow_le_rpow_iff lpNorm_nonneg hL hp0).mp
      rw [lpNorm_power hp0 hv.2.1.1,hLp]
      exact tail_energy hK hp hk (hε j) hz hu hg hn hlam he
    apply (hSob _ _ hv).trans
    exact mul_le_mul_right (by simpa only [ofReal_lpNorm hv.2.1] using ENNReal.ofReal_le_ofReal hH) C
  have ht (x : Plane) : Tendsto (fun j => v j x) atTop (𝓝 (w x)) := by
    have hlo : Tendsto (fun j => w x-2*ε j) atTop (𝓝 (w x)) := by
      simpa only [mul_zero,sub_zero] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_sub (w x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun j => (clip_bounds (hε j) _).2.2) (fun j => (clip_bounds (hε j) _).2.1)
  have hle := Lp.eLpNorm_le_of_ae_tendsto (.of_forall bound) (fun j => (hvm j).aestronglyMeasurable) (.of_forall ht)
  have hf : C*ENNReal.ofReal L ≠ ⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hmem : MemLp w (ENNReal.ofReal (2*p)) volume := ⟨hwm.aestronglyMeasurable,hle.trans_lt (lt_top_iff_ne_top.mpr hf)⟩
  refine ⟨hmem,?_⟩
  have hreal := ENNReal.toReal_mono hf hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hL,toReal_eLpNorm hmem.1] at hreal
  rw [←lpNorm_power (mul_pos (by norm_num) hp0) hmem.1]
  calc
    _ ≤ (C.toReal*L)^(2*p) := Real.rpow_le_rpow lpNorm_nonneg hreal (by positivity)
    _ = ((C.toReal*L)^p)^2 := by
      rw [show 2*p = p*2 by ring,Real.rpow_mul (mul_nonneg ENNReal.toReal_nonneg hL),Real.rpow_two]
    _ = _ := by rw [Real.mul_rpow ENNReal.toReal_nonneg hL,hLp]; dsimp [A]; ring

theorem mass_level_step {p k l B : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hl : k < l)
    {u : Plane → ℝ} (hu : MemLp u (ENNReal.ofReal p) volume) (hm : Measurable u)
    (hW : MemLp (fun x => max 0 (u x-k)) (ENNReal.ofReal (2*p)) volume)
    (hbound : energy (2*p) volume (fun x => max 0 (u x-k)) ≤ (B*tailMass p k u)^2) :
    tailMass p l u ≤ (l/(l-k)^2)^p*(B*tailMass p k u)^2 := by
  let c := l/(l-k)^2
  have hl0 : 0 < l := hk.trans_lt hl
  have hc : 0 ≤ c := div_nonneg hl0.le (sq_nonneg _)
  let W (x : Plane) := max 0 (u x-k)
  have hpt (x : Plane) (hx : l < u x) : ‖u x‖^p ≤ c^p*‖W x‖^(2*p) := by
    have hw : W x = u x-k := max_eq_right (sub_nonneg.mpr (hl.trans hx).le)
    have hc' : u x ≤ c*(W x)^2 := by
      rw [hw,show c = l/(l-k)^2 from rfl,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hl))]
      have h1 : u x*(l-k) ≤ l*(u x-k) := by nlinarith [mul_nonneg hk (sub_nonneg.mpr hx.le)]
      have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hl.le)
      have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.le k) (mul_nonneg hl0.le (sub_nonneg.mpr (hl.trans hx).le))
      nlinarith only [h2,h3]
    rw [Real.norm_of_nonneg (hl0.trans hx).le,Real.norm_of_nonneg (le_max_left ..),
      Real.rpow_mul (le_max_left 0 _) 2 p,Real.rpow_two,←Real.mul_rpow hc (sq_nonneg _)]
    exact Real.rpow_le_rpow (hl0.trans hx).le hc' hp.le
  have hT := measurableSet_lt measurable_const hm (f := fun _ => l)
  have hi := energy_integrable hp hu
  have hwi := energy_integrable (mul_pos (by norm_num) hp) hW
  calc
    _ ≤ ∫ x, c^p*‖W x‖^(2*p) := by
      rw [tailMass,← integral_indicator hT]
      apply integral_mono (hi.indicator hT) (hwi.const_mul _) (fun x => ?_)
      by_cases h : l < u x
      · simpa only [indicator_of_mem (show x ∈ {a | l < u a} from h)] using hpt x h
      · rw [indicator_of_notMem (show x ∉ {a | l < u a} from h)]; positivity
    _ = c^p*energy (2*p) volume W := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hc _)

end BlaschkeLebesgue.ShapeVariation

end

section

open Filter

open scoped Topology

namespace BlaschkeLebesgue.LevelIteration

theorem extinction {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B) (E : ℝ → ℝ)
    (hn : ∀ t, 0 ≤ E t) (hmono : Antitone E) (hinit : E 0 ≤ 1)
    (hstep : ∀ k l : ℝ, 0 ≤ k → k < l → E l ≤ (l/(l-k)^2)^p*(B*E k)^2) :
    ∃ M : ℝ, 0 < M ∧ E M = 0 := by
  let Q := (4:ℝ)^p
  have hQ : 1 < Q := Real.one_lt_rpow (by norm_num) hp
  have hQ0 := zero_lt_one.trans hQ
  let M := ((B^2+1)*Q^2)^p⁻¹
  have hpos : 0 < (B^2+1)*Q^2 := by positivity
  have hM : 0 < M := Real.rpow_pos_of_pos hpos _
  have hMp : M^p = (B^2+1)*Q^2 := by
    rw [show M=((B^2+1)*Q^2)^p⁻¹ from rfl,←Real.rpow_mul hpos.le,inv_mul_cancel₀ hp.ne',Real.rpow_one]
  let k (j : ℕ) := M*(1-1/(2:ℝ)^j)
  have hk0 (j : ℕ) : 0 ≤ k j := mul_nonneg hM.le (sub_nonneg.mpr
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^j) |>.trans (by norm_num)))
  have hkM (j : ℕ) : k j ≤ M := by
    dsimp [k]; nlinarith [div_nonneg hM.le (show (0:ℝ)≤2^j by positivity),
      mul_nonneg hM.le (show 0 ≤ 1/(2:ℝ)^j by positivity)]
  have hgap (j : ℕ) : k (j+1)-k j = M/(2:ℝ)^(j+1) := by dsimp [k]; rw [pow_succ]; ring
  have hinc (j : ℕ) : k j < k (j+1) := sub_pos.mp ((hgap j).symm ▸ div_pos hM (by positivity))
  have hpow (j : ℕ) : ((4:ℝ)^j)^p = Q^j := by
    rw [←Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  have hratio (j : ℕ) : (k (j+1)/(k (j+1)-k j)^2)^p ≤ Q^(j+1)/M^p := by
    rw [←hpow,←Real.div_rpow (by positivity) hM.le]
    apply Real.rpow_le_rpow (div_nonneg (hk0 _) (sq_nonneg _)) _ hp.le
    apply (div_le_div_of_nonneg_right (hkM _) (sq_nonneg _)).trans
    rw [hgap]
    have h4 : (4:ℝ)^(j+1) = ((2:ℝ)^(j+1))^2 := by rw [←pow_mul, mul_comm (j+1),pow_mul]; norm_num
    rw [h4,div_pow,div_div_eq_mul_div]
    field_simp
    norm_num
  have hdec (j : ℕ) : E (k j) ≤ 1/Q^j := by
    induction j with
    | zero => simpa [k] using hinit
    | succ j ih =>
      calc
        E (k (j+1)) ≤ _ := hstep _ _ (hk0 _) (hinc j)
        _ ≤ (Q^(j+1)/M^p)*(B*(1/Q^j))^2 := by
          apply mul_le_mul (hratio j) _ (sq_nonneg _) (by positivity)
          exact sq_le_sq' (by nlinarith [mul_nonneg hB (hn (k j)),mul_nonneg hB (show 0 ≤ 1/Q^j by positivity)])
            (mul_le_mul_of_nonneg_left ih hB)
        _ ≤ 1/Q^(j+1) := by
          rw [hMp,pow_succ]
          field_simp
          nlinarith only [sq_nonneg (Q^j*Q)]
  have hlim : Tendsto (fun j : ℕ => 1/Q^j) atTop (𝓝 0) := by
    simpa only [one_div,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hQ0.le) (inv_lt_one_of_one_lt₀ hQ)
  refine ⟨M,hM,(hn M).antisymm' ?_⟩
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun j => (hmono (hkM j)).trans (hdec j))

end BlaschkeLebesgue.LevelIteration

end

section

open Set Filter Metric MeasureTheory

open scoped ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.MinimizingTrials

open BlaschkeLebesgue.RellichCompactness

namespace BlaschkeLebesgue.GroundStateSelection

def trialRange (K : Set Plane) (p : ℝ) (P : (Plane → ℝ) → Prop) (a : ℝ) :
    Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)) :=
  {U | ∃ (f : Plane → ℝ) (hm : MemLp f (ENNReal.ofReal p) volume),
    ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧ P f ∧ energy p volume f = 1 ∧
    energy p volume (fderiv ℝ f) ≤ a ∧ hm.toLp f = U}

theorem compact_trial_closure {K : Set Plane} (hc : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) (P : (Plane → ℝ) → Prop) (a : ℝ) :
    IsCompact (closure (trialRange K p P a)) := by
  apply IsSeqCompact.isCompact
  intro x hx
  have hn (n : ℕ) : ∃ y ∈ trialRange K p P a, dist (x n) y < 1/((n:ℝ)+1) :=
    Metric.mem_closure_iff.mp (hx n) _ (by positivity)
  choose y hy hdist using hn
  have hymem := hy
  choose f hm hf hs _ hmass he heq using hy
  obtain ⟨U,σ,hσ,ht⟩ := smooth_trials_precompact_toLp hp hc f
    (fun n => (hf n).of_le (by simp)) (fun n => (hs n).trans interior_subset)
    (fun n => (hmass n).le) he hm
  simp only [heq] at ht
  have hxy : Tendsto (fun n => dist (y n) (x n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hdist n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨U,isClosed_closure.mem_of_tendsto ht (.of_forall fun n => subset_closure (hymem (σ n))),
    σ,hσ,ht.congr_dist (hxy.comp hσ.tendsto_atTop)⟩

noncomputable def limitSet (K : Set Plane) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (P : (Plane → ℝ) → Prop) : Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)) :=
  ⋂ n : ℕ, closure (trialRange K p P (firstEigenvalue K p+1/((n:ℝ)+1)))

private theorem range_mono {K : Set Plane} {p a b : ℝ} {P : (Plane → ℝ) → Prop} (h : a ≤ b) :
    trialRange K p P a ⊆ trialRange K p P b := by
  rintro _ ⟨f,hm,hf,hs,hP,hmass,he,rfl⟩
  exact ⟨f,hm,hf,hs,hP,hmass,he.trans h,rfl⟩

theorem limitSet_compact {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) (P : (Plane → ℝ) → Prop) :
    IsCompact (limitSet K p P) :=
  (compact_trial_closure hK hp P _).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure)
    (iInter_subset _ 0)

theorem limitSet_nonempty {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {P : (Plane → ℝ) → Prop}
    (h : ∀ a > firstEigenvalue K p, (trialRange K p P a).Nonempty) :
    (limitSet K p P).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro n
    apply closure_mono (range_mono _)
    apply add_le_add_right
    apply one_div_le_one_div_of_le (by positivity)
    norm_num
  · exact fun n => (h _ (lt_add_of_pos_right _ (by positivity))).closure
  · exact compact_trial_closure hK hp P _
  · exact fun _ => isClosed_closure

theorem exists_maximal_value {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) {P : (Plane → ℝ) → Prop}
    (h : ∀ a > firstEigenvalue K p, (trialRange K p P a).Nonempty)
    (F : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane) → ℝ) (hF : Continuous F) :
    ∃ U ∈ limitSet K p P, ∀ V ∈ limitSet K p P, F V ≤ F U :=
  (limitSet_compact hK hp P).exists_isMaxOn (limitSet_nonempty hK hp h) hF.continuousOn

theorem trials_of_mem {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p) {P : (Plane → ℝ) → Prop}
    {U : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)} (hU : U ∈ limitSet K p P) :
    ∃ (f : ℕ → Plane → ℝ) (hm : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume),
      (∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧ P (f n) ∧ energy p volume (f n) = 1) ∧
      Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)) ∧
      Tendsto (fun n => (hm n).toLp (f n)) atTop (𝓝 U) := by
  have hn (n : ℕ) := Metric.mem_closure_iff.mp (mem_iInter.mp hU n)
      (1/((n:ℝ)+1)) (by positivity)
  choose y hy hdist using hn
  choose f hm hf hs hP hm1 he heq using hy
  refine ⟨f,hm,fun n => ⟨hf n,hs n,hP n,hm1 n⟩,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (firstEigenvalue K p)) _ he
    intro n
    simpa only [hm1 n,mul_one] using eigenvalue_mul_mass hK (hf n) (hs n) hp
  · simp only [heq]
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hdist n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem mem_of_trials {K : Set Plane} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {P : (Plane → ℝ) → Prop} (f : ℕ → Plane → ℝ) (hm : ∀ n, MemLp (f n) (ENNReal.ofReal p) volume)
    (hf : ∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ interior K ∧ P (f n) ∧ energy p volume (f n) = 1)
    (he : Tendsto (fun n => energy p volume (fderiv ℝ (f n))) atTop (𝓝 (firstEigenvalue K p)))
    {U : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)}
    (hU : Tendsto (fun n => (hm n).toLp (f n)) atTop (𝓝 U)) : U ∈ limitSet K p P := by
  apply mem_iInter.mpr
  intro n
  apply isClosed_closure.mem_of_tendsto hU
  filter_upwards [he.eventually_lt_const (lt_add_of_pos_right (firstEigenvalue K p)
    (by positivity : 0 < 1/((n:ℝ)+1)))] with j hj
  exact subset_closure ⟨f j,hm j,(hf j).1,(hf j).2.1,(hf j).2.2.1,(hf j).2.2.2,hj.le,rfl⟩

end BlaschkeLebesgue.GroundStateSelection

end

section

open Set Filter Function MeasureTheory

open scoped RealInnerProductSpace ContDiff Topology ENNReal

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.ShapeVariation

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.GroundStateSelection

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.SymmetricMinimizers

namespace BlaschkeLebesgue.CenteredGroundState

noncomputable def weight (x : Plane) : ℝ := Real.exp (-‖x‖^2)

private theorem weight_cont : Continuous weight := by unfold weight; fun_prop

private theorem weight_nonneg (x : Plane) : 0 ≤ weight x := (Real.exp_pos _).le

private theorem weight_bound (x : Plane) : ‖weight x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (weight_nonneg x)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

noncomputable def moment (p : ℝ) (u : Plane → ℝ) : ℝ := ∫ x, weight x*‖u x‖^p

theorem moment_continuous {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) :
    Continuous (fun U : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane) => moment p U) := by
  apply continuous_iff_seqContinuous.mpr
  intro v U h
  have hlim := GroundStateLimit.lp_limit (fun n => Lp.memLp (v n))
    (U := U) (by simpa only [Lp.toLp_coeFn] using h)
  exact weighted_power_approx hp zero_le_one zero_le_one weight weight_cont.measurable weight_nonneg
    (.of_forall fun x => by simpa only [Real.norm_of_nonneg (weight_nonneg x)] using weight_bound x)
    (fun _ (a : ℝ) => a) (.of_forall fun _ _ => by simp) (fun _ _ _ => rfl) _ _
    (fun n => Lp.memLp (v n)) (Lp.memLp U)
    (fun n => (Lp.memLp (v n)).1) (Lp.memLp U).1 hlim

theorem exists_centered_ground_state {K : Set Plane} (hK : IsCompact K) (hi : (interior K).Nonempty)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ (U : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane))
      (G : Lp (Plane →L[ℝ] ℝ) (ENNReal.ofReal p) (volume : Measure Plane)),
      U ∈ limitSet K p (fun f => ∀ x, 0 ≤ f x) ∧ (∀ᵐ x, 0 ≤ U x) ∧
      ZeroTraceTrial K p U G ∧ energy p volume (U : Plane → ℝ) = 1 ∧
      energy p volume (G : Plane → Plane →L[ℝ] ℝ) = firstEigenvalue K p ∧
      ∀ V ∈ limitSet K p (fun f => ∀ x, 0 ≤ f x), moment p V ≤ moment p U := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hne (a : ℝ) (ha : firstEigenvalue K p < a) :
      (trialRange K p (fun f => ∀ x, 0 ≤ f x) a).Nonempty := by
    obtain ⟨f,hf,he⟩ := exists_nonnegative_minimizing_sequence hK hi hp
    obtain ⟨j,hj⟩ := (he.eventually_lt_const ha).exists
    have hc : HasCompactSupport (f j) := hK.of_isClosed_subset (isClosed_tsupport _)
      ((hf j).2.1.trans interior_subset)
    have hm : MemLp (f j) (ENNReal.ofReal p) volume := (hf j).1.continuous.memLp_of_hasCompactSupport hc
    exact ⟨_,f j,hm,(hf j).1,(hf j).2.1,(hf j).2.2.2,(hf j).2.2.1,hj.le,rfl⟩
  obtain ⟨U,hU,hmax⟩ := exists_maximal_value hK hp.le hne _ (moment_continuous hp.le)
  obtain ⟨f,hm,hf,he,hlim⟩ := trials_of_mem hK hp0 hU
  obtain ⟨G,hz,hu,hg⟩ := GroundStateLimit.attained_of_value_limit hK hp f
    (fun n => ⟨(hf n).1,(hf n).2.1,(hf n).2.2.2⟩) he hm U hlim
  exact ⟨U,G,hU,nonnegative_lp_limit hp0 hm (Lp.memLp U) (fun n => (hf n).2.2.1)
    (GroundStateLimit.lp_limit hm hlim),hz,hu,hg,hmax⟩

theorem ordered_of_moment {p s : ℝ} (hp : 0 < p) (hs : 0 < s) {n : Plane} (hn : ‖n‖ = 1)
    {u : Plane → ℝ} (hu : Measurable u) (hm : MemLp u (ENNReal.ofReal p) volume)
    (hnn : ∀ᵐ x, 0 ≤ u x)
    (hmax : moment p (sort (mirror n s) {x | ⟪n,x⟫<s} u) ≤ moment p u) :
    ∀ᵐ x ∂volume.restrict {x : Plane | ⟪n,x⟫<s}, u (mirror n s x) ≤ u x := by
  let e := mirror n s
  let F := {x : Plane | ⟪n,x⟫<s}
  let f (x : Plane) := ‖u x‖^p
  obtain ⟨hF,hd,hcover⟩ := mirror_halves hn s
  have hmpr := Caps.rigid_measurePreserving e
  have hnn' := hmpr.quasiMeasurePreserving.tendsto_ae.eventually hnn
  have hfi : Integrable f := energy_integrable hp hm
  have hfie : Integrable (fun x => f (e x)) :=
    (hmpr.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hfi
  have hfm : Measurable f := hu.norm.pow_const _
  have hsort : ∀ᵐ x, ‖sort e F u x‖^p = sort e F f x := by
    filter_upwards [hnn,hnn'] with x hx hy
    have h1 : 0 ≤ u (e x) := hy
    rcases le_total (u x) (u (e x)) with h | h
    · have h' : f x ≤ f (e x) := by
        simpa only [f,Real.norm_of_nonneg hx,Real.norm_of_nonneg h1] using Real.rpow_le_rpow hx h hp.le
      by_cases hF' : x ∈ F
      · simp only [sort,if_pos hF',max_eq_right h,max_eq_right h']; rfl
      · simp only [sort,if_neg hF',min_eq_left h,min_eq_left h']; rfl
    · have h' : f (e x) ≤ f x := by
        simpa only [f,Real.norm_of_nonneg hx,Real.norm_of_nonneg h1] using Real.rpow_le_rpow h1 h hp.le
      by_cases hF' : x ∈ F
      · simp only [sort,if_pos hF',max_eq_left h,max_eq_left h']; rfl
      · simp only [sort,if_neg hF',min_eq_right h,min_eq_right h']; rfl
  have hsi : Integrable (sort e F f) := (hfi.norm.add hfie.norm).mono'
    (measurable_sort e hF hfm).aestronglyMeasurable (by
      filter_upwards with x
      change ‖sort e F f x‖ ≤ ‖f x‖+‖f (e x)‖
      by_cases hx : x ∈ F <;> rcases le_total (f x) (f (e x)) with h | h <;>
        simp [sort,hx,h])
  have hw := weight_cont.measurable.aestronglyMeasurable (μ := (volume : Measure Plane))
  have hwb : ∀ᵐ x : Plane, ‖weight x‖ ≤ 1 := .of_forall weight_bound
  have hgain : Integrable (fun x => (weight x-weight (e x))*max (f (e x)-f x) 0) :=
    (hfie.sub hfi).pos_part.bdd_mul (hw.sub ((weight_cont.comp e.continuous).measurable.aestronglyMeasurable))
      (.of_forall fun x => (norm_sub_le _ _).trans (add_le_add (weight_bound x) (weight_bound (e x))))
  have hmax' : (∫ x, weight x*sort e F f x) ≤ ∫ x, weight x*f x := by
    calc
      _ = moment p (sort e F u) := integral_congr_ae (hsort.mono fun x hx => congrArg (weight x*·) hx.symm)
      _ ≤ _ := hmax
  have h := near_side_dominates e (mirror_involutive hn s) hF hd hcover weight f
    (by filter_upwards [ae_restrict_mem hF] with x hx; exact Real.exp_lt_exp.mpr (strict_radial_weight hn hs hx))
    (hfi.bdd_mul hw hwb) (hsi.bdd_mul hw hwb) hgain.integrableOn hmax'
  filter_upwards [h,ae_restrict_of_ae hnn,ae_restrict_of_ae hnn'] with x hx h0 h1
  have h1' : 0 ≤ u (e x) := h1
  change ‖u (e x)‖^p ≤ ‖u x‖^p at hx
  rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg h1'] at hx
  exact (Real.rpow_le_rpow_iff h1' h0 hp).mp hx

end BlaschkeLebesgue.CenteredGroundState

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal ContDiff

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.MinimizingTrials

open BlaschkeLebesgue.GroundStateSelection

namespace BlaschkeLebesgue.Polarization

theorem sort_memLp {e : Plane ≃ᵃⁱ[ℝ] Plane} {F : Set Plane} (hF : MeasurableSet F)
    {q : ℝ≥0∞} {f : Plane → ℝ} (hfm : Measurable f) (hf : MemLp f q volume) :
    MemLp (sort e F f) q volume := by
  have hcomp := hf.comp_measurePreserving (rigid_measurePreserving e)
  apply (hf.norm.add hcomp.norm).mono' (measurable_sort e hF hfm).aestronglyMeasurable
  filter_upwards with x
  change ‖sort e F f x‖ ≤ ‖f x‖+‖f (e x)‖
  by_cases hx : x∈F <;> rcases le_total (f x) (f (e x)) with h | h <;> simp [sort,hx,h]

noncomputable def sortLp (e : Plane ≃ᵃⁱ[ℝ] Plane) (F : Set Plane) (hF : MeasurableSet F)
    {q : ℝ≥0∞} (U : Lp ℝ q (volume : Measure Plane)) : Lp ℝ q (volume : Measure Plane) :=
  (sort_memLp (e := e) hF (Lp.stronglyMeasurable U).measurable (Lp.memLp U)).toLp _

private theorem sort_diff {e : Plane ≃ᵃⁱ[ℝ] Plane} {F : Set Plane} {f g : Plane → ℝ} (x : Plane) :
    |sort e F f x-sort e F g x| ≤ |f x-g x|+|f (e x)-g (e x)| := by
  have aux (a b c d : ℝ) :
      |max a b-max c d| ≤ |a-c|+|b-d| ∧ |min a b-min c d| ≤ |a-c|+|b-d| := by
    rcases le_total a b with h | h <;> rcases le_total c d with h' | h' <;>
      simp only [max_eq_left h,max_eq_right h,min_eq_left h,min_eq_right h,max_eq_left h',max_eq_right h',
        min_eq_left h',min_eq_right h'] <;> constructor <;>
      apply abs_le.mpr <;> constructor <;> linarith [le_abs_self (a-c),neg_le_abs (a-c),le_abs_self (b-d),
        neg_le_abs (b-d),abs_nonneg (a-c),abs_nonneg (b-d)]
  by_cases hx : x∈F
  · simpa only [sort,if_pos hx] using (aux (f x) (f (e x)) (g x) (g (e x))).1
  · simpa only [sort,if_neg hx] using (aux (f x) (f (e x)) (g x) (g (e x))).2

theorem lpNorm_sort_diff (e : Plane ≃ᵃⁱ[ℝ] Plane) (F : Set Plane) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f g : Plane → ℝ} (hf : MemLp f q volume) (hg : MemLp g q volume) :
    lpNorm (sort e F f-sort e F g) q volume ≤ 2*lpNorm (f-g) q volume := by
  let d := f-g
  have dmem := hf.sub hg
  have dmem' := dmem.comp_measurePreserving (rigid_measurePreserving e)
  let B : Plane → ℝ := fun x => ‖d x‖+‖d (e x)‖
  have hB : MemLp B q volume := dmem.norm.add dmem'.norm
  have hbound := lpNorm_mono_real hB (f := sort e F f-sort e F g) (fun x => sort_diff x)
  have heq : lpNorm (d ∘ e) q volume = lpNorm d q volume := by
    rw [←toReal_eLpNorm dmem'.1,←toReal_eLpNorm dmem.1,eLpNorm_comp_measurePreserving dmem.1 (rigid_measurePreserving e)]
  have htri := lpNorm_add_le dmem.norm (g := fun x => ‖d (e x)‖) hq
  change lpNorm B q volume ≤ lpNorm (fun x => ‖d x‖) q volume+lpNorm (fun x => ‖(d ∘ e) x‖) q volume at htri
  rw [lpNorm_norm dmem.1,lpNorm_norm dmem'.1,heq] at htri
  exact hbound.trans (by dsimp [d] at htri; linarith)

theorem sort_energy (e : Plane ≃ᵃⁱ[ℝ] Plane) (hInv : Involutive e) {F : Set Plane}
    (hF : MeasurableSet F) (hd : Disjoint F (e '' F)) (hcover : ∀ᵐ x, x∈F ∪ e '' F)
    {p : ℝ} (hp : 0<p) {f : Plane → ℝ} (hfm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) volume) :
    energy p volume (sort e F f)=energy p volume f :=
  sort_integral e hInv hF hd hcover f hfm (measurable_norm.pow_const p) (energy_integrable hp hf)

private theorem dist_trials {q : ℝ≥0∞} [Fact (1 ≤ q)] {f g : Plane → ℝ}
    (hf : MemLp f q volume) (hg : MemLp g q volume) :
    dist (hf.toLp f) (hg.toLp g) = lpNorm (f-g) q volume := by
  rw [dist_eq_norm,←MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm (hf.sub hg).1]

private theorem lp_power_PolarizedLimit {q : ℝ} (hq : 0<q) {f : Plane → ℝ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    ‖hf.toLp f‖^q = energy q volume f := by
  rw [Lp.norm_toLp,toReal_eLpNorm hf.1,lpNorm_power hq hf.1]

private theorem mem_of_asymptotic_trials {K : Set Plane} (hK : IsCompact K) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0<p) (w : ℕ → Plane → ℝ)
    (hw : ∀ n, ContDiff ℝ ∞ (w n) ∧ tsupport (w n) ⊆ interior K ∧ ∀ x, 0 ≤ w n x)
    (hm : ∀ n, MemLp (w n) (ENNReal.ofReal p) volume)
    (hMass : Tendsto (fun n => energy p volume (w n)) atTop (𝓝 1))
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 (firstEigenvalue K p)))
    (hE : ∀ n, energy p volume (fderiv ℝ (w n)) ≤ b n)
    {V : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)}
    (hV : Tendsto (fun n => (hm n).toLp (w n)) atTop (𝓝 V)) :
    V ∈ limitSet K p (fun f => ∀ x, 0 ≤ f x) := by
  let m (n : ℕ) := energy p volume (w n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hMass.eventually_const_lt zero_lt_one)
  let c (n : ℕ) := (m (n+N))^(-p⁻¹)
  let g (n : ℕ) := c n • w (n+N)
  have hc (n) : 0<c n := Real.rpow_pos_of_pos (hN _ (by omega)) _
  have hcPow (n) : (c n)^p = (m (n+N))⁻¹ := by
    have hn := hN (n+N) (by omega)
    rw [show (c n)^p = ((m (n+N))^(-p⁻¹))^p by rfl,←Real.rpow_mul hn.le]
    rw [show -p⁻¹*p = -1 by field_simp,Real.rpow_neg_one]
  have hscale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E) (n : ℕ) :
      energy p volume (c n • f)=c n^p*energy p volume f := by
    simp only [energy,Pi.smul_apply,norm_smul_of_nonneg (hc n).le,Real.mul_rpow (hc n).le (norm_nonneg _),integral_const_mul]
  have hm1 (n) : energy p volume (g n) = 1 := by
    rw [show g n = c n • w (n+N) by rfl,hscale,hcPow]
    exact inv_mul_cancel₀ (ne_of_gt (hN (n+N) (by omega)))
  have hgm (n) : MemLp (g n) (ENNReal.ofReal p) volume := (hm (n+N)).const_smul _
  have hsupport (n) : tsupport (g n) ⊆ interior K :=
    (tsupport_smul_subset_right (fun _ : Plane => c n) (w (n+N))).trans (hw _).2.1
  have hgs (n) := (hw (n+N)).1.const_smul (c n)
  have ht : Tendsto c atTop (𝓝 1) := by
    simpa only [c,m,comp_apply,Real.one_rpow] using (hMass.comp (tendsto_add_atTop_nat N)).rpow_const
      (p := -p⁻¹) (Or.inl one_ne_zero)
  refine mem_of_trials g hgm (fun n => ⟨hgs n,hsupport n,fun x => mul_nonneg (hc n).le ((hw _).2.2 x),hm1 n⟩) ?_ ?_
  · have hbound : Tendsto (fun n => c n^p*b (n+N)) atTop (𝓝 (firstEigenvalue K p)) := by
      simpa only [comp_apply,Real.one_rpow,one_mul] using (ht.rpow_const (p := p) (Or.inr hp.le)).mul (hb.comp (tendsto_add_atTop_nat N))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    · intro n
      simpa only [hm1 n,mul_one] using eigenvalue_mul_mass (f := g n) hK (hgs n) (hsupport n) hp
    · intro n
      change energy p volume (fderiv ℝ (c n • w (n+N))) ≤ _
      rw [fderiv_const_smul_field,hscale]
      exact mul_le_mul_of_nonneg_left (hE _) (Real.rpow_nonneg (hc n).le _)
  · have hh (n) : (hgm n).toLp (g n) = c n • (hm (n+N)).toLp (w (n+N)) := MemLp.toLp_const_smul _ _
    simp only [hh]
    simpa only [comp_apply,one_smul] using ht.smul (hV.comp (tendsto_add_atTop_nat N))

theorem sortLp_mem_limitSet {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    {n : Plane} (hn : ‖n‖=1) {s : ℝ} (hs : 0<s) (hsym : MapsTo (mirror n 0) K K)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1≤p)
    {U : Lp ℝ (ENNReal.ofReal p) (volume : Measure Plane)}
    (hU : U ∈ limitSet K p (fun f => ∀ x, 0 ≤ f x)) :
    sortLp (mirror n s) {x : Plane | ⟪n,x⟫<s} (mirror_halves hn s).1 U ∈
      limitSet K p (fun f => ∀ x, 0 ≤ f x) := by
  let q := ENNReal.ofReal p
  let e := mirror n s
  let F := {x : Plane | ⟪n,x⟫<s}
  obtain ⟨hF,hd,hcover⟩ := mirror_halves hn s
  have hp0 : 0<p := by linarith
  obtain ⟨f,hm,hf,hE,hA⟩ := trials_of_mem hK hp0 hU
  let ε (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  have hε (i) : 0<ε i := by dsimp [ε]; positivity
  let w (i : ℕ) := smoothSort n s (ε i) (f i)
  let v (i : ℕ) := sort e F (f i)
  have hc (i) : HasCompactSupport (f i) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hf i).2.1.trans interior_subset)
  have hcar (i) := smoothSort_carrier hn hs hconv hsym (hf i).2.2.1 (hc i) (hf i).2.1
  have hsw (i) : tsupport (w i) ⊆ interior K := by
    obtain ⟨_,_,hS,hw,_⟩ := hcar i
    exact (hw _ (hε i)).trans hS
  have hsv (i) : tsupport (v i) ⊆ K := by
    obtain ⟨_,_,hS,_,hv⟩ := hcar i
    exact hv.trans (hS.trans interior_subset)
  have hcw (i) : HasCompactSupport (w i) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((hsw i).trans interior_subset)
  have hws (i) : ContDiff ℝ ∞ (w i) := smooth_sort hn s (hε i) _ (hf i).1
  have hwm (i) : MemLp (w i) q volume := (hws i).continuous.memLp_of_hasCompactSupport (hcw i)
  have hvm (i) : MemLp (v i) q volume := sort_memLp hF (hf i).1.continuous.measurable (hm i)
  let u := sort e F U
  have hum : MemLp u q volume := sort_memLp hF (Lp.stronglyMeasurable U).measurable (Lp.memLp U)
  let V := hum.toLp u
  let I := K.indicator (fun _ => (1:ℝ))
  have hI : MemLp I q volume := memLp_indicator_const q hK.measurableSet 1 (Or.inr hK.measure_lt_top.ne)
  have hwv (i) : lpNorm (w i-v i) q volume ≤ (2*ε i)*lpNorm I q volume := by
    have hI' := hI.const_smul (2*ε i)
    have hbound : ∀ x, ‖(w i-v i) x‖ ≤ ((2*ε i) • I) x := by
      intro x
      by_cases hx : x∈K
      · simpa [I,hx,Real.norm_eq_abs] using smoothSort_error n s (hε i) (f i) x
      · have hw0 : w i x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (interior_subset (hsw i h)))
        have hv0 : v i x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsv i h))
        simp [hw0,hv0,I,hx]
    refine (lpNorm_mono_real hI' hbound).trans_eq ?_
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (mul_nonneg (by norm_num) (hε i).le)]
  have hwLim : Tendsto (fun i => (hwm i).toLp (w i)) atTop (𝓝 V) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hbnd (i) : dist ((hwm i).toLp (w i)) V ≤
        (2*ε i)*lpNorm I q volume+2*lpNorm (f i-(U : Plane → ℝ)) q volume := by
      refine (dist_triangle _ ((hvm i).toLp (v i)) _).trans ?_
      rw [dist_trials (hwm i) (hvm i),show V=hum.toLp u by rfl,dist_trials (hvm i) hum]
      exact add_le_add (hwv i) (lpNorm_sort_diff e F Fact.out (hm i) (Lp.memLp U))
    have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun _ => dist_nonneg) hbnd (by
      simpa using ((heps.const_mul 2).mul_const (lpNorm I q volume)).add
        ((BlaschkeLebesgue.GroundStateLimit.lp_limit hm hA).const_mul 2))
  have hun : ‖U‖^p=1 := by
    apply tendsto_nhds_unique (hA.norm.rpow_const (p := p) (Or.inr hp0.le))
    simp only [lp_power_PolarizedLimit hp0,(hf _).2.2.2]
    exact tendsto_const_nhds
  have hvmass : ‖V‖^p=1 := by
    rw [show V=hum.toLp u by rfl,lp_power_PolarizedLimit hp0 hum,sort_energy e (mirror_involutive hn s) hF hd hcover hp0
       (Lp.stronglyMeasurable U).measurable (Lp.memLp U),←lp_power_PolarizedLimit hp0 (Lp.memLp U),Lp.toLp_coeFn,hun]
  have hmLim : Tendsto (fun i => energy p volume (w i)) atTop (𝓝 1) := by
    simpa only [lp_power_PolarizedLimit hp0,hvmass] using hwLim.norm.rpow_const (p := p) (Or.inr hp0.le)
  exact mem_of_asymptotic_trials hK hp0 w (fun i => ⟨hws i,hsw i,smoothSort_nonneg s (hε i) (hf i).2.2.1⟩)
    hwm hmLim _ hE (fun i => smoothSort_energy hn s (hε i) (hf i).1 (hc i) (hcw i) hp) hwLim

end BlaschkeLebesgue.Polarization

end

section

open Set Filter Function Metric MeasureTheory Topology

open scoped RealInnerProductSpace ENNReal

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.DirectionalOrder

private lemma mirror_zero_near_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) {u : Plane → ℝ}
    (hu : MemLp u q volume) {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ s : ℝ, 0 < s → ∀ᵐ x, ⟪n,x⟫ < s → u (mirror n s x) ≤ u x) :
    ∀ᵐ x, ⟪n,x⟫ < 0 → u (mirror n 0 x) ≤ u x := by
  let e (s : ℝ) : C(Plane,Plane) := ⟨mirror n s,(mirror n s).continuous⟩
  have hc : Continuous e := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ℝ × Plane => mirror n z.1 z.2)
    simp only [mirror_apply hn]
    fun_prop
  let t (k : ℕ) := 1/((k:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htpos k : 0 < t k := by dsimp [t]; positivity
  have hm (s : ℝ) : MeasurePreserving (e s) volume volume := BlaschkeLebesgue.Caps.rigid_measurePreserving _
  have hlim := (tendsto_const_nhds (x := hu.toLp u) (f := atTop (α := ℕ))).compMeasurePreservingLp
    ((hc.tendsto 0).comp ht) (fun k => hm (t k)) (hm 0) hq
  have hmeas := tendstoInMeasure_of_tendsto_Lp hlim
  have hpoint : TendstoInMeasure volume (fun k x => u (mirror n (t k) x)) atTop (fun x => u (mirror n 0 x)) :=
    hmeas.congr (fun k => (hu.comp_measurePreserving (hm (t k))).coeFn_toLp)
      (hu.comp_measurePreserving (hm 0)).coeFn_toLp
  obtain ⟨σ,_,hs⟩ := hpoint.exists_seq_tendsto_ae
  filter_upwards [hs,ae_all_iff.2 (fun k => hord (t k) (htpos k))] with x hx horder
  intro hx0
  exact le_of_tendsto hx (Eventually.of_forall fun k => horder (σ k) (hx0.trans (htpos _)))

theorem mirror_zero_symmetry {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) {u : Plane → ℝ}
    (hu : MemLp u q volume) {n : Plane} (hn : ‖n‖ = 1)
    (hord : ∀ d ∈ ({n,-n} : Set Plane), ∀ s : ℝ, 0 < s →
      ∀ᵐ x, ⟪d,x⟫ < s → u (mirror d s x) ≤ u x) :
    ∀ᵐ x, u (mirror n 0 x) = u x := by
  have hpos := mirror_zero_near_le hq hu hn (hord n (by simp))
  have hn' : ‖-n‖ = 1 := by simpa using hn
  have hneg := mirror_zero_near_le hq hu hn' (hord (-n) (by simp))
  have hmirror (x : Plane) : mirror (-n) 0 x = mirror n 0 x := by
    rw [mirror_apply hn',mirror_apply hn,inner_neg_left]
    module
  have hupp : ∀ᵐ x : Plane, u (mirror n 0 x) ≤ u x := by
    filter_upwards [hpos,hneg,mirror_gap_conull hn 0] with x hp hm hx
    rcases lt_or_gt_of_ne hx with h|h
    · exact hp h
    · rw [← hmirror]
      exact hm (by simpa only [inner_neg_left,neg_lt_zero] using h)
  filter_upwards [hupp,(BlaschkeLebesgue.Caps.rigid_measurePreserving (mirror n 0)).quasiMeasurePreserving.tendsto_ae.eventually hupp] with x hx hx'
  exact le_antisymm hx (by simpa only [mirror_involutive hn 0 x] using hx')

end BlaschkeLebesgue.DirectionalOrder

end

section

open Set Filter Function MeasureTheory

open scoped RealInnerProductSpace Topology ENNReal

open OMA.S_arxiv_2011_07244 BlaschkeLebesgue.ShapeVariation

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.GroundStateSelection

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.CenteredGroundState

namespace BlaschkeLebesgue.DirectionalOrder

theorem exists_ordered_ground_state {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {p : ℝ} (hp : 1 < p) :
    ∃ (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ), Measurable u ∧ Measurable G ∧
      (∀ᵐ x, 0 ≤ u x) ∧ ZeroTraceTrial K p u G ∧ energy p volume u = 1 ∧
      energy p volume G = firstEigenvalue K p ∧
      ∀ n : Plane, ‖n‖ = 1 → MapsTo (mirror n 0) K K →
        (∀ s > (0:ℝ), ∀ᵐ x, ⟪n,x⟫<s → u (mirror n s x) ≤ u x) ∧
        (∀ᵐ x, 0 < ⟪n,x⟫ → G x n ≤ 0) ∧ (∀ᵐ x, u (mirror n 0 x) = u x) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨U,G,hU,h0,hz,hm,he,hmax⟩ := exists_centered_ground_state hK hi hp
  have hu := (Lp.stronglyMeasurable U).measurable
  have hord (n : Plane) (hn : ‖n‖=1) (hK' : MapsTo (mirror n 0) K K) (s : ℝ) (hs : 0<s) :
      ∀ᵐ x, ⟪n,x⟫<s → U (mirror n s x) ≤ U x := by
    let F := {x : Plane | ⟪n,x⟫<s}
    let e := mirror n s
    have hF := (mirror_halves hn s).1
    have hsrt := sortLp_mem_limitSet hK hc hn hs hK' hp.le hU
    have ha : (sortLp e F hF U : Plane → ℝ) =ᵐ[volume] sort e F U :=
      (sort_memLp (e := e) hF hu (Lp.memLp U)).coeFn_toLp
    have heq : moment p (sortLp e F hF U) = moment p (sort e F U) :=
      integral_congr_ae (ha.mono fun x h => congrArg (fun t : ℝ => weight x*‖t‖^p) h)
    exact (ae_restrict_iff' hF).mp (ordered_of_moment (zero_lt_one.trans hp) hs hn hu (Lp.memLp U) h0
      (heq ▸ hmax _ hsrt))
  refine ⟨U,G,hu,(Lp.stronglyMeasurable G).measurable,h0,hz,hm,he,fun n hn hsym =>
    ⟨hord n hn hsym,outward_weak_derivative_nonpos hp.le hK hz hu hn (hord n hn hsym),?_⟩⟩
  apply mirror_zero_symmetry (by simp : ENNReal.ofReal p ≠ ⊤) (Lp.memLp U) hn
  intro d hd
  rcases Set.mem_insert_iff.mp hd with h | h
  · exact h ▸ hord n hn hsym
  · have hd' := Set.mem_singleton_iff.mp h
    subst d
    have hn' : ‖-n‖=1 := by simpa using hn
    have hm' (x : Plane) : mirror (-n) 0 x = mirror n 0 x := by
      rw [mirror_apply hn',mirror_apply hn,inner_neg_left]; module
    exact hord (-n) hn' fun x hx => by rw [hm']; exact hsym hx

end BlaschkeLebesgue.DirectionalOrder

end

section

open Set Filter MeasureTheory Function

open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace

open OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.GroundStateConvexity BlaschkeLebesgue.Polarization

namespace BlaschkeLebesgue.ShapeVariation

theorem ground_essentially_bounded {K : Set Plane} (hK : IsCompact K) {p : ℝ} (hp : 1 < p)
    {u : Plane → ℝ} {G : Plane → Plane →L[ℝ] ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hn : ∀ᵐ x, 0 ≤ u x)
    (hm : energy p volume u = 1) (he : energy p volume G = firstEigenvalue K p) :
    ∃ M : ℝ, 0 < M ∧ ∀ᵐ x, u x ≤ M := by
  have hp0 := zero_lt_one.trans hp
  have hlam : 0 ≤ firstEigenvalue K p := he ▸ integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  have hmass : (∫ x, |u x|^p) = 1 := by simpa only [energy,Real.norm_eq_abs] using hm
  have hsat : (∫ x, ‖G x‖^p) = firstEigenvalue K p*(∫ x, |u x|^p) := by simpa only [energy,hmass,mul_one] using he
  obtain ⟨B,hB,hgain⟩ := truncation_gain hK hp hz hu hg hn hlam hsat
  have hi := energy_integrable hp0 hz.1
  have hnE (t : ℝ) : 0 ≤ tailMass p t u := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hmono : Antitone (fun t => tailMass p t u) := by
    intro k l h
    apply setIntegral_mono_set hi.integrableOn (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (.of_forall fun x hx => h.trans_lt hx)
  have hinit : tailMass p 0 u ≤ 1 :=
    (setIntegral_le_integral hi (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans_eq hm
  obtain ⟨M,hM,ht⟩ := LevelIteration.extinction hp0 hB _ hnE hmono hinit (fun k l hk hl =>
    mass_level_step hp0 hk hl hz.1 hu (hgain k hk).1 (hgain k hk).2)
  refine ⟨M,hM,?_⟩
  have hT : MeasurableSet {x | M < u x} := measurableSet_lt measurable_const hu
  have he0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (f := ae (volume.restrict {x | M<u x})) fun x => Real.rpow_nonneg (norm_nonneg (u x)) p)
    hi.integrableOn).mp ht
  filter_upwards [(ae_restrict_iff' hT).mp he0] with x hx
  by_contra! hh
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hM.trans hh).ne') p).ne' (hx hh)

theorem exists_bounded_ordered_ground_state {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {p : ℝ} (hp : 1 < p) :
    ∃ (u : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) (M : ℝ), Measurable u ∧ Measurable G ∧
      (∀ᵐ x, 0 ≤ u x ∧ u x ≤ M) ∧ ZeroTraceTrial K p u G ∧ energy p volume u = 1 ∧
      energy p volume G = firstEigenvalue K p ∧
      ∀ n : Plane, ‖n‖ = 1 → MapsTo (mirror n 0) K K →
        (∀ s > (0:ℝ), ∀ᵐ x, ⟪n,x⟫<s → u (mirror n s x) ≤ u x) ∧
        (∀ᵐ x, 0 < ⟪n,x⟫ → G x n ≤ 0) ∧ (∀ᵐ x, u (mirror n 0 x) = u x) := by
  obtain ⟨u,G,hu,hg,hn,hz,hm,he,hord⟩ := DirectionalOrder.exists_ordered_ground_state hK hc hi hp
  obtain ⟨M,_,hM⟩ := ground_essentially_bounded hK hp hz hu hg hn hm he
  exact ⟨u,G,M,hu,hg,hn.and hM,hz,hm,he,hord⟩

end BlaschkeLebesgue.ShapeVariation

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.Caps BlaschkeLebesgue.H2Endpoints BlaschkeLebesgue.CircularHexagons

open BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleRadii

open scoped Topology ContDiff

namespace BlaschkeLebesgue.RadialDeformation

structure GaugeBody (K : Set Plane) : Prop where
  convex : Convex ℝ K
  closed : IsClosed K
  zero_nhds : K ∈ 𝓝 0
  outer : K ⊆ closedBall 0 1

theorem hexagon_gaugeBody {r : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r ≤ 1/2) {u : Fin 3 → Plane}
    (hu : IsEquilateralFrame u) : GaugeBody (circularHexagon r u) := by
  have hr := minRadius_pos.trans_le hlo
  refine ⟨convex_hexagon hlo hhi hu,?_,?_,?_⟩
  · rw [hexagon_eq_disks hlo hhi hu]; exact isClosed_iInter fun _ => isClosed_closedBall
  · rw [← mem_interior_iff_mem_nhds,hexagon_interior_eq_balls hlo hhi hu]; exact mem_iInter.mpr fun s => (side_sector hlo hhi hu s).1
  · exact (hexagon_subset_radialCaps hr.le hu.1).trans ((radialCaps_subset_outer hr.le hhi hu.1).trans (closedBall_subset_closedBall (by linarith)))

end BlaschkeLebesgue.RadialDeformation

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal ContDiff

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells BlaschkeLebesgue.LogEstimate

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.Caps BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.HexagonComparison BlaschkeLebesgue.PiconeRange

open BlaschkeLebesgue.GroundStateConvexity

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

private theorem native_integrable {p : ℝ} (hp : 1<p) {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P)
    (hcP : HasCompactSupport P) (h0 : P 0=0) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hu : Measurable u) (hg : Measurable G) (hz : ZeroTraceTrial K p u G) :
    Integrable (fun x => flux p (G x) (D.rawGradient P u G x)) ∧
    Integrable (fun x => mass p (u x) (D.rawValue P u x)) := by
  obtain ⟨hv,hH⟩ := D.raw_meas hP hu hg
  obtain ⟨hvm,hHm⟩ := D.raw_mem hp.le hP hcP h0 hz.1 hz.2.1
  exact ⟨integrable_flux hp hz.2.1 hHm hg hH,integrable_mass hp hz.1 hvm hu hv⟩

private theorem swapped_integrable {p : ℝ} (hp : 1<p) {P : ℝ×ℝ→ℝ} (hP : ContDiff ℝ ∞ P)
    (hcP : HasCompactSupport P) (h0 : P 0=0) {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ}
    (hu : Measurable u) (hg : Measurable G) (hz : ZeroTraceTrial K p u G) :
    Integrable (fun x => flux p (reflectedG D.E G x) (D.swappedGradient P u G x)) ∧
    Integrable (fun x => mass p (u (D.E x)) (P (u (D.E x),u x))) := by
  obtain ⟨hf,hm⟩ := D.native_integrable hp hP hcP h0 hu hg hz
  have he := rigid_measurePreserving D.E
  have hQ (x : Plane) : flux p (reflectedG D.E G x) (D.swappedGradient P u G x) =
      flux p (G (D.E x)) (D.rawGradient P u G (D.E x)) := by
    rw [←D.pull_gradient]; exact rigid_flux _ _ _ _
  simp_rw [hQ]
  refine ⟨he.integrable_comp_of_integrable hf,?_⟩
  simpa only [comp_def,rawValue,show ∀ x, D.E (D.E x)=x from bisect_involutive _ _]
    using he.integrable_comp_of_integrable hm

theorem picone_proportional {p M : ℝ} (hp : 1<p) (hK : IsCompact K) (hc : Convex ℝ K)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial K p u G)
    (hu : Measurable u) (hg : Measurable G) (hbound : ∀ᵐ x, u x∈Icc 0 M)
    (hm : 0<∫ x, |u x|^p) (he : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p))
    (hSign : ∀ᵐ x ∂volume.restrict (D.region 0), flux p (G x) (coeff D.independent 0) ≤ 0)
    {n : Plane} (hn : ‖n‖=1) (hnK : MapsTo (mirror n 0) K K)
    (hside : ∀ x, 0≤⟪n,x⟫ ↔ 0≤D.X 1 x) (hside' : ∀ x, 0<⟪n,x⟫ ↔ 0<D.X 1 x)
    (husym : ∀ᵐ x, u (mirror n 0 x)=u x) :
    ∀ᵐ x, x∈D.region 0 → u x<u (D.E x) → u x • reflectedG D.E G x=u (D.E x) • G x := by
  let v := u ∘ D.E
  let H := reflectedG D.E G
  let A := D.region 0 ∩ {x | u x<v x}
  let ν := volume.restrict A
  let R := (InnerProductSpace.toDual ℝ Plane).symm
  let g (x : Plane) := R (G x)
  let h (x : Plane) := R (H x)
  let eig := firstEigenvalue K p
  have hA : MeasurableSet A := (D.open_region 0).measurableSet.inter (measurableSet_lt hu (hu.comp D.E.continuous.measurable))
  have hfinite : volume A ≠ ⊤ := ((measure_mono (show A⊆closedBall D.c 1 from
    fun _ hx => ball_subset_closedBall hx.1.2)).trans_lt (isCompact_closedBall D.c 1).measure_lt_top).ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hfinite
  have hR := (rigid_measurePreserving D.E).quasiMeasurePreserving.tendsto_ae
  have hvb : ∀ᵐ x, v x∈Icc 0 M := hR.eventually hbound
  have hpos := GroundStatePositivity.positive_ae_interior hp hK hc hz hu hg (hbound.mono fun _ hx => hx.1) hm he
  have hV : ∀ᵐ x ∂ν, 0<u x ∧ 0<v x ∧ u x≤M ∧ v x≤M := by
    apply (ae_restrict_iff' hA).mpr
    filter_upwards [hbound,hvb,hpos,hR.eventually hpos] with x h1 h2 h3 h4 hA'
    exact ⟨h3 (D.region_interior 0 hA'.1),h4 (D.region_interior 1 ((D.reflected_region 0 x).2 hA'.1)),h1.2,h2.2⟩
  let F (ε : ℝ) (x : Plane) := weakFluxDiff p ((u x+ε)/(v x+ε)) ((v x+ε)/(u x+ε)) (g x) (h x)
  have hreg (ε : ℝ) (hε : 0<ε) : Integrable (F ε) ν ∧
      (∫ x, F ε x ∂ν) ≤ eig * ∫ x, massDefect p ε (u x) (v x) ∂ν := by
    let U := upper p ε M
    let L := lower p ε M
    have hU := upper_smooth p M hε
    have hL := lower_smooth p M hε
    let fU (x : Plane) := flux p (G x) (D.rawGradient U u G x)
    let fL (x : Plane) := flux p (H x) (D.swappedGradient L u G x)
    let mU (x : Plane) := mass p (u x) (D.rawValue U u x)
    let mL (x : Plane) := mass p (v x) (L (v x,u x))
    have hUset : (D.region 0 ∩ {x | 0<D.rawValue U u x} : Set Plane) =ᵐ[volume] A := by
      filter_upwards [hbound,hvb] with x h1 h2
      exact propext (and_congr_right fun _ => upper_pos_iff (zero_lt_one.trans hp) hε h1 h2)
    have hLset : (D.region 0 ∩ {x | 0<L (v x,u x)} : Set Plane) =ᵐ[volume] A := by
      filter_upwards [hbound,hvb] with x h1 h2
      exact propext (and_congr_right fun _ => lower_pos_iff (zero_lt_one.trans hp) hε h2 h1)
    have hW := D.signed_positive hK hp hz hu hg he hSign hU (upper_compact p ε M) (upper_diag p M hε)
    have hX := D.even_positive_reflected hK hp hz hu hg he hn hnK hside hside' husym hL (lower_compact p ε M) (lower_diag p M hε)
    dsimp only at hW hX
    rw [Measure.restrict_congr_set hUset] at hW
    rw [Measure.restrict_congr_set hLset] at hX
    change eig*(∫ x, mU x ∂ν)≤∫ x, fU x ∂ν at hW
    change (∫ x, fL x ∂ν)=eig*∫ x, mL x ∂ν at hX
    obtain ⟨hfU,hmU⟩ := D.native_integrable hp hU (upper_compact p ε M) (upper_diag p M hε 0) hu hg hz
    obtain ⟨hfL,hmL⟩ := D.swapped_integrable hp hL (lower_compact p ε M) (lower_diag p M hε 0) hu hg hz
    have hfo : (fun x => fL x-fU x) =ᵐ[ν] F ε := by
      filter_upwards [hV] with x hx
      exact flux_bridge hε ⟨hx.1.le,hx.2.2.1⟩ ⟨hx.2.1.le,hx.2.2.2⟩ (G x) (H x)
    have hmo : (fun x => mL x-mU x) =ᵐ[ν] fun x => massDefect p ε (u x) (v x) := by
      filter_upwards [hV] with x hx
      exact mass_bridge hε hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    refine ⟨(hfL.integrableOn.sub hfU.integrableOn).congr hfo,?_⟩
    rw [←integral_congr_ae hfo,←integral_congr_ae hmo,integral_sub (show Integrable fL ν from hfL.integrableOn) (show Integrable fU ν from hfU.integrableOn),
      integral_sub (show Integrable mL ν from hmL.integrableOn) (show Integrable mU ν from hmU.integrableOn),mul_sub]
    exact sub_le_sub hX.le hW
  have hP := ae_proportional_of_mixed_tests ν g h hp (u := u) (v := v) hu.aemeasurable
    (hu.comp D.E.continuous.measurable).aemeasurable hV (eig := eig)
    (fun ε hε => by simpa only [F,weakFluxDiff_eq_remainders hp] using (hreg ε hε).1)
    (fun ε hε => by simpa only [F,weakFluxDiff_eq_remainders hp] using (hreg ε hε).2)
  have hfinal : ∀ᵐ x ∂ν, u x • H x=v x • G x := by
    filter_upwards [hV,hP] with x hx h'
    apply R.injective
    rw [map_smul,map_smul]
    change u x • h x=v x • g x
    rw [h',smul_smul,mul_div_cancel₀ _ hx.1.ne']
  filter_upwards [(ae_restrict_iff' hA).mp hfinal] with x hx hF hlt using hx ⟨hF,hlt⟩

theorem exists_ordered_hexagon_state {r p : ℝ} (hlo : 1-1/Real.sqrt 3 ≤ r) (hhi : r≤1/2)
    {a : Fin 3→Plane} (ha : IsEquilateralFrame a) (hp : 1<p) :
    let K := circularHexagon r a
    ∃ (u : Plane→ℝ) (G : Plane→Plane→L[ℝ]ℝ) (M : ℝ), Measurable u ∧ Measurable G ∧
      (∀ᵐ x, u x∈Icc 0 M) ∧ ZeroTraceTrial K p u G ∧ energy p volume u=1 ∧
      energy p volume G=firstEigenvalue K p ∧
      ∀ i : Side, let D := actualCell hlo hhi ha i
        ∀ᵐ x, x∈D.region 0 → u (D.E x)≤u x := by
  let K := circularHexagon r a
  have hB := RadialDeformation.hexagon_gaugeBody hlo hhi ha
  have hK : IsCompact K := (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset hB.closed hB.outer
  have hI : (interior K).Nonempty := ⟨0,mem_interior_iff_mem_nhds.mpr hB.zero_nhds⟩
  obtain ⟨u,G,M,hu,hg,hb,hz,hm,he,hord⟩ := exists_bounded_ordered_ground_state hK hB.convex hI hp
  refine ⟨u,G,M,hu,hg,hb,hz,hm,he,?_⟩
  have hm1 : (∫ x, |u x|^p)=1 := by simpa only [energy,Real.norm_eq_abs] using hm
  have hm' : 0<∫ x, |u x|^p := hm1 ▸ zero_lt_one
  have he' : (∫ x, ‖G x‖^p)=firstEigenvalue K p*(∫ x, |u x|^p) := by simpa only [energy,hm1,mul_one] using he
  intro i
  let D := actualCell hlo hhi ha i
  obtain ⟨n,_,hn,_,hnK,_,hs,hs',_⟩ := actual_cell_normals hlo hhi ha i
  have hSign := actual_normal_sign hlo hhi ha i p (G := G) fun m hm hmk => (hord m hm hmk).2.1
  exact D.ground_state_order_of_picone hp hK hB.convex hz hu hg (hb.mono fun _ h => h.1) hm' he'
    (D.picone_proportional hp hK hB.convex hz hu hg hb hm' he' hSign hn hnK hs hs' (hord n hn hnK).2.2)

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.CircleReflection

open OMA.R_arxiv_2011_07244_R1

namespace BlaschkeLebesgue.ReflectedBoundaryStress

noncomputable def sideReflection (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Plane ≃ᵃⁱ[ℝ] Plane :=
  bisect ((1-r) • u s.val.1) ((-r) • u s.val.2)

end BlaschkeLebesgue.ReflectedBoundaryStress

end

section

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244

open BlaschkeLebesgue.Caps BlaschkeLebesgue.CircularSectors BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.ReflectedBoundaryStress

open scoped Topology ContDiff

namespace BlaschkeLebesgue.LocalDiskWork

def patch (r : ℝ) (u : Fin 3 → Plane) (s : Side) : Set Plane :=
  interior (sideWedge r u s) ∩ sideReflection r u s ⁻¹' interior (sideWedge r u s)

end BlaschkeLebesgue.LocalDiskWork

end

section

open Set Filter Function MeasureTheory Topology Metric

open scoped RealInnerProductSpace NNReal ENNReal

open OMA.S_arxiv_2011_07244 OMA.R_arxiv_2011_07244_R1

open BlaschkeLebesgue.ShapeVariation BlaschkeLebesgue.ComparisonCells

open BlaschkeLebesgue.Polarization BlaschkeLebesgue.Caps BlaschkeLebesgue.CircleReflection

open BlaschkeLebesgue.CircularHexagons BlaschkeLebesgue.CircularSectors

open BlaschkeLebesgue.LocalDiskWork BlaschkeLebesgue.ReflectedBoundaryStress

namespace BlaschkeLebesgue.MixedBoundaryTests.Cell

variable {K : Set Plane} (D : Cell K)

theorem closer_inner (x : Plane) : dist x D.b<dist x D.a ↔ D.X 0 x<D.X 1 x := by
  let A := D.a-D.q
  let B := D.b-D.q
  let y := x-D.q
  have hN : ‖A‖=‖B‖ := by
    have hh := D.E.dist_map D.a D.q
    rw [D.fixed_q,bisect_left] at hh
    simpa only [A,B,dist_eq_norm] using hh.symm
  have hNe : 0<‖A-B‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro hz
    have H := (coord_vector D.independent)
    change coeff D.independent 0 A=1 ∧ coeff D.independent 0 B=0 ∧ _ at H
    exact one_ne_zero (H.1.symm.trans ((congrArg (coeff D.independent 0) (sub_eq_zero.mp hz)).trans H.2.1))
  have he : y=D.X 0 x • A+D.X 1 x • B := coord_expansion D.independent x
  have hsq : dist x D.a^2-dist x D.b^2 = (D.X 1 x-D.X 0 x)*‖A-B‖^2 := by
    rw [dist_eq_norm,dist_eq_norm,show x-D.a=y-A by dsimp [y,A]; abel,
      show x-D.b=y-B by dsimp [y,B]; abel,norm_sub_sq_real y A,norm_sub_sq_real y B,norm_sub_sq_real A B]
    simp only [he,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm B A,hN]
    ring
  calc dist x D.b<dist x D.a ↔ dist x D.b^2<dist x D.a^2 := (sq_lt_sq₀ dist_nonneg dist_nonneg).symm
       _ ↔ 0<(D.X 1 x-D.X 0 x)*‖A-B‖^2 := by rw [←hsq,sub_pos]
       _ ↔ _ := by rw [mul_pos_iff_of_pos_right hNe,sub_pos]

private theorem wedge_coordinate {r : ℝ} (hlo : 1-1/Real.sqrt 3≤r) (hhi : r≤1/2)
    {u : Fin 3→Plane} (hu : IsEquilateralFrame u) (s : Side) :
    let D := actualCell hlo hhi hu s
    ∀ x∈sideWedge r u s, 0≤D.X 1 x := by
  let D := actualCell hlo hhi hu s
  let ξ := (1-2*r)/(2-3*r)
  let e := u s.val.1
  let L := coeff D.independent 1
  have hξ : ξ < 1-r := by
    dsimp [ξ]; rw [div_lt_iff₀ (show 0<2-3*r by linarith)]; nlinarith [sq_nonneg (r-1/2)]
  have hA : D.a-D.q=(1-r-ξ) • e := (sub_smul ..).symm
  have hL : L (D.a-D.q)=0 := (coord_vector D.independent).2.2.1
  rw [hA,map_smul,smul_eq_mul] at hL
  have hLe := (mul_eq_zero.mp hL).resolve_left (sub_pos.mpr hξ).ne'
  have hq : L D.q=0 := by change L (ξ • e)=0; simp [hLe]
  have ha : L D.a=0 := by
    have H := (coord_vector D.independent).2.2.1
    change L (D.a-D.q)=0 at H
    simpa [hq] using H
  have hb : L D.b=1 := by
    have H := (coord_vector D.independent).2.2.2
    change L (D.b-D.q)=1 at H
    simpa [hq] using H
  change ∀ x∈sideWedge r u s, 0≤D.X 1 x
  rintro x ⟨l,t,_,ht,hx⟩
  change x=l • D.a+t • D.b at hx
  change 0≤L (x-D.q)
  simpa only [hx,map_sub,map_add,map_smul,ha,hb,hq,smul_eq_mul,mul_zero,mul_one,zero_add,sub_zero] using ht

theorem order_on_patch {r p : ℝ} (hlo : 1-1/Real.sqrt 3≤r) (hhi : r≤1/2)
    {a : Fin 3→Plane} (ha : IsEquilateralFrame a) (i : Side) (hp : 0<p)
    {u : Plane→ℝ} {G : Plane→Plane→L[ℝ]ℝ} (hz : ZeroTraceTrial (circularHexagon r a) p u G)
    (horder : let D := actualCell hlo hhi ha i
      ∀ᵐ x, x∈D.region 0 → u (D.E x)≤u x) :
    let D := actualCell hlo hhi ha i
    ∀ᵐ x, x∈patch r a i → dist x D.b≤dist x D.a → u (D.E x)≤u x := by
  let D := actualCell hlo hhi ha i
  have hB := RadialDeformation.hexagon_gaugeBody hlo hhi ha
  have hK := (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset hB.closed hB.outer
  obtain ⟨n,_,hn,_,_,_,hs,hs',_⟩ := actual_cell_normals hlo hhi ha i
  have hN : ∀ᵐ x, D.X 1 x≠0 := by
    filter_upwards [mirror_gap_conull hn 0] with x hx h0
    apply hx
    exact le_antisymm (le_of_not_gt fun h => ((hs' x).mp h).ne' h0) ((hs x).mpr h0.ge)
  have hR := (rigid_measurePreserving D.E).quasiMeasurePreserving.tendsto_ae
  filter_upwards [horder,hR.eventually hN,D.fields_outside hp hK hz] with x hu hne hout hpatch hdist
  rcases hdist.eq_or_lt with h|h
  · rw [show D.E x=x from bisect_fixed h.symm]
  by_cases hB : x∈ball D.c 1
  · have hX := lt_of_le_of_ne (wedge_coordinate hlo hhi ha i (D.E x) (interior_subset hpatch.2)) hne.symm
    have h0 : D.X 1 (D.E x)=D.X 0 x := (coeff_reflection D.independent D.fixed_q x).2
    exact hu ⟨⟨h0 ▸ hX,(D.closer_inner x).1 h⟩,hB⟩
  · exact le_of_eq ((hout hB).2.2.1.trans (hout hB).1.symm)

end BlaschkeLebesgue.MixedBoundaryTests.Cell

end

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244
open BlaschkeLebesgue.MixedBoundaryTests BlaschkeLebesgue.MixedBoundaryTests.Cell
open BlaschkeLebesgue.GroundStateConvexity
theorem OMA.solution : OMA.R_arxiv_2011_07244_R1_H2_R1.H2 := by
  intro a ha p hp r hr
  obtain ⟨f,G,M,hf,hG,hb,hz,hm,he,ho⟩ := exists_ordered_hexagon_state hr.1.le hr.2.le ha hp
  refine ⟨f,G,M,hf,hG,hb,hz,?_,he,?_⟩
  · simpa only [energy,Real.norm_eq_abs] using hm
  · intro i j hij
    exact order_on_patch hr.1.le hr.2.le ha ⟨(i,j),hij⟩ (by linarith : 0<p) hz (ho _)

