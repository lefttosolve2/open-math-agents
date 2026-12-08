import OMAStatements.S_mo_222175

/-
Crux: for every N d : ℕ, X : Set (AmbientMatrix N),
A : Set (ProjectiveChart X d), f : Equiv.Perm X, a b : ProjectiveChart X d,
and z : Coordinates d, if IsHolomorphicIsometry A f, a ∈ A, b ∈ A,
and z ∈ coordinateDomain a b f, then, writing F := coordinateMap a b f,
  ricci a z = (jacobian F z).conjTranspose * ricci b (F z) * jacobian F z.
The determinant congruence adds log of the squared norm of a nonvanishing
holomorphic determinant to the potential. Its mixed Hessian vanishes locally.
-/

open OMA.S_mo_222175
open scoped ContDiff BigOperators Matrix ComplexConjugate
open Filter Topology

noncomputable section

private def second {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (z u v : E) : F :=
  fderiv 𝕜 (fderiv 𝕜 f) z u v

private theorem second_iterated {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (z u v : E) :
    iteratedFDeriv 𝕜 2 f z ![u, v] = second (𝕜 := 𝕜) f z u v := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  rfl

private def mixed {d : ℕ} (f : Coordinates d → ℝ) (z u v : Coordinates d) : ℂ :=
  (((second (𝕜 := ℝ) f z u v + second (𝕜 := ℝ) f z (Complex.I • u) (Complex.I • v) : ℝ) : ℂ)
     + Complex.I * ((second (𝕜 := ℝ) f z (Complex.I • u) v -
        second (𝕜 := ℝ) f z u (Complex.I • v) : ℝ) : ℂ)) / 4

private theorem mixedHessian_entry {d : ℕ} (f : Coordinates d → ℝ) (z : Coordinates d)
    (i j : Fin d) :
    mixedHessian f z i j = mixed f z (Pi.single i 1) (Pi.single j 1) := by
  simp only [mixedHessian, mixed, second_iterated]

private theorem second_comp {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : E → F} {g : F → G} {z : E}
    (hf : ContDiffAt 𝕜 2 f z) (hg : ContDiffAt 𝕜 2 g (f z)) (u v : E) :
    second (𝕜 := 𝕜) (g ∘ f) z u v =
      fderiv 𝕜 g (f z) (second (𝕜 := 𝕜) f z u v) +
        second (𝕜 := 𝕜) g (f z) (fderiv 𝕜 f z u) (fderiv 𝕜 f z v) := by
  have hfd := hf.differentiableAt (by norm_num)
  have hf' : DifferentiableAt 𝕜 (fderiv 𝕜 f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg' : DifferentiableAt 𝕜 (fderiv 𝕜 g) (f z) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv 𝕜 (g ∘ f) =ᶠ[𝓝 z] fun y =>
      (fderiv 𝕜 g (f y)).comp (fderiv 𝕜 f y) := by
    filter_upwards [(hf.eventually (by norm_num)).mono
        (fun y hy => hy.differentiableAt (by norm_num)),
      hfd.continuousAt.eventually ((hg.eventually (by norm_num)).mono
        (fun y hy => hy.differentiableAt (by norm_num)))] with y hy hy'
    exact fderiv_comp y hy' hy
  have hc := fderiv_comp z hg' hfd
  change fderiv 𝕜 (fun y => fderiv 𝕜 g (f y)) z = _ at hc
  unfold second
  have hd := fderiv_clm_comp (c := fun y => fderiv 𝕜 g (f y)) (hg'.comp z hfd) hf'
  rw [he.fderiv_eq, hd, hc]
  rfl

private theorem second_restrict {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {f : Coordinates d → E}
    {z : Coordinates d} (hf : AnalyticAt ℂ f z) (u v : Coordinates d) :
    second (𝕜 := ℝ) f z u v = second (𝕜 := ℂ) f z u v := by
  have he : fderiv ℝ f =ᶠ[𝓝 z] fun y => (fderiv ℂ f y).restrictScalars ℝ :=
    hf.eventually_analyticAt.mono fun _ hy => hy.differentiableAt.fderiv_restrictScalars ℝ
  unfold second
  rw [he.fderiv_eq]
  exact congrArg (fun A : Coordinates d →L[ℝ] Coordinates d →L[ℝ] E => A u v)
    ((ContinuousLinearMap.restrictScalarsL ℂ (Coordinates d) E ℝ ℝ).hasFDerivAt.comp z
      (hf.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ)).fderiv

private theorem mixed_star {d : ℕ} {f : Coordinates d → ℝ} {z : Coordinates d}
    (hf : ContDiffAt ℝ 2 f z) (u v : Coordinates d) :
    star (mixed f z v u) = mixed f z u v := by
  have hs (u v : Coordinates d) :
      second (𝕜 := ℝ) f z u v = second (𝕜 := ℝ) f z v u :=
    hf.isSymmSndFDerivAt (by simp) u v
  unfold mixed
  rw [hs v u, hs (Complex.I • v) (Complex.I • u), hs (Complex.I • v) u,
    hs v (Complex.I • u)]
  simp only [star_div₀, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat, Complex.ofReal_sub, map_sub]
  ring

private theorem mixedHessian_hermitian {d : ℕ} {f : Coordinates d → ℝ} {z : Coordinates d}
    (hf : ContDiffAt ℝ 2 f z) : (mixedHessian f z).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, mixedHessian_entry]
  exact mixed_star hf _ _

private def mixedRight {d : ℕ} (f : Coordinates d → ℝ) (z u : Coordinates d) :
    Coordinates d →ₗ[ℂ] ℂ := by
  have hadd (v w : Coordinates d) : mixed f z u (v + w) = mixed f z u v + mixed f z u w := by
    simp only [mixed, second, smul_add, map_add, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  refine { toFun := mixed f z u, map_add' := hadd, map_smul' := ?_ }
  intro c v
  have hreal (r : ℝ) (w : Coordinates d) : mixed f z u (r • w) = (r : ℂ) * mixed f z u w := by
    simp only [mixed, second, smul_comm Complex.I r w, map_smul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  have hi (w : Coordinates d) : mixed f z u (Complex.I • w) = Complex.I * mixed f z u w := by
    simp only [mixed, second, smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
    ring_nf
    rw [show Complex.I ^ 2 = -1 by rw [pow_two, Complex.I_mul_I]]
    ring
  conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
  change mixed f z u (c.re • v + c.im • (Complex.I • v)) = c * mixed f z u v
  rw [hadd, hreal, hreal, hi]
  calc
    _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * mixed f z u v := by ring
    _ = _ := by rw [Complex.re_add_im]

private theorem mixedRight_sum {d : ℕ} (f : Coordinates d → ℝ)
    (z u v : Coordinates d) :
    mixed f z u v = ∑ j, v j * mixed f z u (Pi.single j 1) := by
  change mixedRight f z u v = _
  conv_lhs => rw [← (Pi.basisFun ℂ (Fin d)).sum_repr v]
  simp [mixedRight, Pi.basisFun_apply, smul_eq_mul]

private theorem mixedLeft_sum {d : ℕ} {f : Coordinates d → ℝ} {z : Coordinates d}
    (hf : ContDiffAt ℝ 2 f z) (u v : Coordinates d) :
    mixed f z u v = ∑ i, star (u i) * mixed f z (Pi.single i 1) v := by
  calc
    mixed f z u v = star (mixed f z v u) := (mixed_star hf u v).symm
    _ = _ := by simp [mixedRight_sum f z v u, star_sum, star_mul, mixed_star hf, mul_comm]

private theorem mixedHessian_comp {d : ℕ} {f : Coordinates d → Coordinates d}
    {g : Coordinates d → ℝ} {z : Coordinates d} (hf : AnalyticAt ℂ f z)
    (hg : ContDiffAt ℝ 2 g (f z)) :
    mixedHessian (g ∘ f) z =
      (jacobian f z)ᴴ * mixedHessian g (f z) * jacobian f z := by
  have hr : ContDiffAt ℝ 2 f z := hf.contDiffAt.restrict_scalars ℝ
  have h (u v : Coordinates d) :
      mixed (g ∘ f) z u v = mixed g (f z) (fderiv ℂ f z u) (fderiv ℂ f z v) := by
    have hI (v : Coordinates d) : fderiv ℂ f z (Complex.I • v) = Complex.I • fderiv ℂ f z v :=
      map_smul _ _ _
    have h₂ (u v : Coordinates d) :
        second (𝕜 := ℂ) f z (Complex.I • u) v =
          second (𝕜 := ℂ) f z u (Complex.I • v) := by
      simp only [second, map_smul, smul_apply]
    have h₃ (u v : Coordinates d) :
        second (𝕜 := ℂ) f z (Complex.I • u) (Complex.I • v) =
          -second (𝕜 := ℂ) f z u v := by
      rw [h₂]
      simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, second, map_neg]
    have hD (v : Coordinates d) : fderiv ℝ f z v = fderiv ℂ f z v :=
      DFunLike.congr_fun (hf.differentiableAt.fderiv_restrictScalars ℝ) v
    simp only [mixed, second_comp hr hg, hD, hI, second_restrict hf, h₂ u v, h₃ u v,
      map_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
    ring
  ext i j
  rw [mixedHessian_entry, h, mixedLeft_sum hg, Matrix.mul_assoc, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mixedRight_sum, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, jacobian, mixedHessian_entry]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem mixedHessian_congr {d : ℕ} {f g : Coordinates d → ℝ} {z : Coordinates d}
    (h : f =ᶠ[𝓝 z] g) : mixedHessian f z = mixedHessian g z := by
  have hh : iteratedFDeriv ℝ 2 f z = iteratedFDeriv ℝ 2 g z :=
    (h.iteratedFDeriv ℝ 2).eq_of_nhds
  ext i j
  unfold mixedHessian
  rw [hh]

private theorem mixedHessian_sub {d : ℕ} {f g : Coordinates d → ℝ} {z : Coordinates d}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    mixedHessian (f - g) z = mixedHessian f z - mixedHessian g z := by
  have hh := iteratedFDeriv_sub_apply hf hg
  ext i j
  simp only [mixedHessian, hh, sub_apply, Matrix.sub_apply,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

private theorem mixedHessian_re {d : ℕ} {f : Coordinates d → ℂ} {z : Coordinates d}
    (hf : AnalyticAt ℂ f z) : mixedHessian (fun x => (f x).re) z = 0 := by
  have hr : ContDiffAt ℝ 2 f z := hf.contDiffAt.restrict_scalars ℝ
  have hh (u v : Coordinates d) :
      second (𝕜 := ℝ) (fun x => (f x).re) z u v = (second (𝕜 := ℂ) f z u v).re := by
    change second (𝕜 := ℝ) (Complex.reCLM ∘ f) z u v = _
    rw [second_comp hr Complex.reCLM.contDiff.contDiffAt, second_restrict hf]
    have h : fderiv ℝ (⇑Complex.reCLM) = fun _ => Complex.reCLM :=
      funext fun _ => Complex.reCLM.fderiv
    simp [second, h]
  ext i j
  rw [mixedHessian_entry, Matrix.zero_apply]
  unfold mixed
  rw [hh, hh, hh, hh]
  simp only [second, map_smul, smul_apply, smul_eq_mul, sub_self,
    Complex.ofReal_zero, mul_zero, add_zero]
  simp [← mul_assoc, Complex.I_mul_I]

private theorem mixedHessian_log_normSq {d : ℕ} {f : Coordinates d → ℂ} {z : Coordinates d}
    (hf : AnalyticAt ℂ f z) (hf0 : f z ≠ 0) :
    mixedHessian (fun x => Real.log (Complex.normSq (f x))) z = 0 := by
  let q : Coordinates d → ℂ := fun x => f x / f z
  let F : Coordinates d → ℂ := fun x => 2 * Complex.log (q x) + (Real.log (Complex.normSq (f z)) : ℂ)
  have hq : AnalyticAt ℂ q z := hf.div_const
  have hqz : q z = 1 := div_self hf0
  have hF : AnalyticAt ℂ F z := by
    have hlog := hq.clog (show q z ∈ Complex.slitPlane by simp [hqz])
    exact (analyticAt_const.mul hlog).add analyticAt_const
  suffices he : (fun x => Real.log (Complex.normSq (f x))) =ᶠ[𝓝 z] fun x => (F x).re by
    rw [mixedHessian_congr he, mixedHessian_re hF]
  have hne : ∀ᶠ x in 𝓝 z, f x ≠ 0 :=
    hf.continuousAt.eventually_ne hf0
  filter_upwards [hne] with x hx
  have hqx : q x ≠ 0 := div_ne_zero hx hf0
  have hfact : f x = q x * f z := (div_mul_cancel₀ (f x) hf0).symm
  conv_lhs => rw [hfact, map_mul, Real.log_mul (by simpa using hqx) (by simpa using hf0)]
  simp [F, Complex.mul_re, Complex.log_re, Complex.normSq_eq_norm_sq, Real.log_pow]

private theorem normSq_smooth {d : ℕ} {n : ℕ∞ω} {f : Coordinates d → ℂ}
    {z : Coordinates d} (hf : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun w => Complex.normSq (f w)) z := by
  rw [show (fun w => Complex.normSq (f w)) =
    (fun w => (f w).re ^ 2 + (f w).im ^ 2) by funext w; simp [Complex.normSq_apply, pow_two]]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp z hf).pow 2).add
    ((Complex.imCLM.contDiff.contDiffAt.comp z hf).pow 2)

private theorem potential_smooth {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) {z : Coordinates d} (hz : z ∈ a.param.source) :
    ContDiffAt ℝ ∞ (fubiniStudyPotential a.lift) z := by
  have ha : ContDiffAt ℝ ∞ a.lift z := (a.analytic_lift z hz).contDiffAt.restrict_scalars ℝ
  have hsum : ContDiffAt ℝ ∞ (fun w => ∑ k, Complex.normSq (a.lift w k)) z :=
    ContDiffAt.sum fun k _ => normSq_smooth (contDiffAt_pi.mp ha k)
  have hn : (∑ k, Complex.normSq (a.lift z k)) ≠ 0 := by
    intro h
    apply a.lift_ne_zero z hz
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ Finset.univ) => Complex.normSq_nonneg (a.lift z k))).mp h
    funext k
    exact Complex.normSq_eq_zero.mp (hh k (Finset.mem_univ k))
  exact hsum.log hn

private theorem metric_entry_smooth {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) {z : Coordinates d} (hz : z ∈ a.param.source) (i j : Fin d) :
    ContDiffAt ℝ 2 (fun w => metric a w i j) z := by
  have h := (potential_smooth a hz).iteratedFDeriv_right (i := 2) (m := 2) (by
    change ((2 : ℕ∞) : ℕ∞ω) + ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact_mod_cast (show (2 : ℕ∞) + 2 ≤ ⊤ from le_top))
  have he (v : Fin 2 → Coordinates d) : ContDiffAt ℝ 2
      (fun w => iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) w v) z :=
    ((ContinuousMultilinearMap.apply ℝ _ ℝ v).contDiff.contDiffAt.comp z h)
  unfold metric mixedHessian
  change ContDiffAt ℝ 2 (fun w => (_ : ℂ) / 4) z
  dsimp only
  apply ContDiffAt.div_const
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z ((he _).add (he _))).add
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z ((he _).sub (he _)))))

private theorem metric_unit {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) {z : Coordinates d} (hz : z ∈ a.param.source) :
    IsUnit (metric a z) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply (Matrix.mulVecLin (metric a z)).ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  have hp := (a.positive z hz).2 v hv0
  change (metric a z).mulVec v = 0 at hv
  change 0 < (star v ⬝ᵥ (metric a z).mulVec v).re at hp
  simp [hv] at hp

private theorem metric_det_real {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) {z : Coordinates d} (hz : z ∈ a.param.source) :
    ((metric a z).det.re : ℂ) = (metric a z).det := by
  apply RCLike.conj_eq_iff_re.mp
  have hh : (metric a z).IsHermitian := (a.positive z hz).1
  change star (metric a z).det = _
  rw [← Matrix.det_conjTranspose, hh.eq]

private theorem metric_det_re_ne {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) {z : Coordinates d} (hz : z ∈ a.param.source) :
    (metric a z).det.re ≠ 0 := by
  intro h
  have h0 := ((Matrix.isUnit_iff_isUnit_det _).mp (metric_unit a hz)).ne_zero
  apply h0
  rw [← metric_det_real a hz, h, Complex.ofReal_zero]

private theorem ricciPotential_smooth {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) {z : Coordinates d} (hz : z ∈ a.param.source) :
    ContDiffAt ℝ 2 (fun w => -Real.log (metric a w).det.re) z := by
  have hd : ContDiffAt ℝ 2 (fun w => (metric a w).det) z := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ =>
      contDiffAt_const.mul (contDiffAt_prod fun i _ => metric_entry_smooth a hz (σ i) i)
  exact ((Complex.reCLM.contDiff.contDiffAt.comp z hd).log (metric_det_re_ne a hz)).neg

private theorem jacobian_det_analytic {d : ℕ} {f : Coordinates d → Coordinates d}
    {z : Coordinates d} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => (jacobian f w).det) z := by
  have h (i j : Fin d) : AnalyticAt ℂ (fun w => jacobian f w i j) z := by
    let L : (Coordinates d →L[ℂ] Coordinates d) →L[ℂ] Coordinates d :=
      ContinuousLinearMap.apply ℂ (Coordinates d) (Pi.single j 1)
    exact ((ContinuousLinearMap.proj i : Coordinates d →L[ℂ] ℂ).analyticAt _).comp
      ((L.analyticAt (fderiv ℂ f z)).comp hf.fderiv)
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => h (σ i) i)

private theorem ricci_covariance {N d : ℕ} {X : Set (AmbientMatrix N)}
    {A : Set (ProjectiveChart X d)} {f : Equiv.Perm X} (hf : IsHolomorphicIsometry A f)
    {a b : ProjectiveChart X d} (ha : a ∈ A) (hb : b ∈ A)
    {z : Coordinates d} (hz : z ∈ coordinateDomain a b f) :
    let F := coordinateMap a b f
    ricci a z = (jacobian F z)ᴴ * ricci b (F z) * jacobian F z := by
  let F := coordinateMap a b f
  change ricci a z = (jacobian F z)ᴴ * ricci b (F z) * jacobian F z
  have hOpen : IsOpen (coordinateDomain a b f) :=
    (hf.1.comp_continuousOn a.param.continuousOn).isOpen_inter_preimage
      a.param.open_source b.param.open_target
  obtain ⟨hAn, hIso⟩ := hf.2.2 a ha b hb
  have hF : AnalyticAt ℂ F z := hAn z hz
  have hJ : AnalyticAt ℂ (fun y => (jacobian F y).det) z := jacobian_det_analytic hF
  have hSource {y : Coordinates d} (hy : y ∈ coordinateDomain a b f) :
      F y ∈ b.param.source := b.param.map_target hy.2
  have hdet {y : Coordinates d} (hy : y ∈ coordinateDomain a b f) :
      (metric a y).det.re =
        (metric b (F y)).det.re * Complex.normSq (jacobian F y).det := by
    calc
      (metric a y).det.re =
          (star (jacobian F y).det * (metric b (F y)).det * (jacobian F y).det).re := by
        simpa only [Matrix.det_mul, Matrix.det_conjTranspose] using
          congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.det.re) (hIso y hy)
      _ = _ := by
        rw [← Complex.ofReal_re ((metric b (F y)).det.re * Complex.normSq (jacobian F y).det)]
        congr 1
        rw [Complex.ofReal_mul, metric_det_real b (hSource hy),
          Complex.normSq_eq_conj_mul_self, Complex.star_def]
        ring
  have hJ0 {y : Coordinates d} (hy : y ∈ coordinateDomain a b f) :
      (jacobian F y).det ≠ 0 := by
    intro h0
    apply metric_det_re_ne a hy.1
    simp [hdet hy, h0]
  let p : Coordinates d → ℝ := fun y => -Real.log (metric b y).det.re
  let q : Coordinates d → ℝ := fun y => Real.log (Complex.normSq (jacobian F y).det)
  have hp : ContDiffAt ℝ 2 p (F z) := ricciPotential_smooth b (hSource hz)
  have hq : ContDiffAt ℝ 2 q z := by
    have hn : ContDiffAt ℝ 2 (fun y => Complex.normSq (jacobian F y).det) z :=
      normSq_smooth (hJ.contDiffAt.restrict_scalars ℝ)
    exact hn.log (by simpa using hJ0 hz)
  have he : (fun y => -Real.log (metric a y).det.re) =ᶠ[𝓝 z] (p ∘ F) - q := by
    filter_upwards [hOpen.mem_nhds hz] with y hy
    change -Real.log (metric a y).det.re = -Real.log (metric b (F y)).det.re -
      Real.log (Complex.normSq (jacobian F y).det)
    rw [hdet hy, Real.log_mul (metric_det_re_ne b (hSource hy)) (by simpa using hJ0 hy)]
    ring
  unfold ricci
  rw [mixedHessian_congr he,
    mixedHessian_sub (hp.comp z (hF.contDiffAt.restrict_scalars ℝ)) hq,
    show mixedHessian q z = 0 from mixedHessian_log_normSq hJ (hJ0 hz), sub_zero]
  exact mixedHessian_comp hF hp

private theorem hermitian_value {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (v : Coordinates d) :
    star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
  rw [← Matrix.star_dotProduct (M.mulVec v) v, Matrix.star_mulVec, hM.eq,
    ← Matrix.dotProduct_mulVec]

private theorem invariant_scalar {d : ℕ} [Nonempty (Fin d)] {ι : Type*}
    (G R : Matrix (Fin d) (Fin d) ℂ) (J : ι → Matrix (Fin d) (Fin d) ℂ)
    (hGu : IsUnit G) (hGh : G.IsHermitian) (hRh : R.IsHermitian)
    (hGp : ∀ v : Coordinates d, v ≠ 0 → 0 < (star v ⬝ᵥ G.mulVec v).re)
    (hG : ∀ i, G = (J i)ᴴ * G * J i) (hR : ∀ i, R = (J i)ᴴ * R * J i)
    (hirr : ∀ W : Submodule ℝ (Coordinates d),
      (∀ i v, v ∈ W → (J i).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ c : ℝ, R = (c : ℂ) • G := by
  have hGdet := (Matrix.isUnit_iff_isUnit_det G).mp hGu
  let B := G⁻¹ * R
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.mulVecLin B)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hvB : B.mulVec v = μ • v := hv.apply_eq_smul
  have hvG : R.mulVec v = μ • G.mulVec v := by
    rw [← Matrix.mulVec_smul, ← hvB, Matrix.mulVec_mulVec]
    exact congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.mulVec v)
      (Matrix.mul_nonsing_inv_cancel_left G R hGdet).symm
  let W : Submodule ℝ (Coordinates d) :=
    ((R - μ • G).mulVecLin.ker).restrictScalars ℝ
  have hW (w : Coordinates d) : w ∈ W ↔ R.mulVec w = μ • G.mulVec w := by
    change (R - μ • G).mulVec w = 0 ↔ _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]
  have hInv (i : ι) (w : Coordinates d) (hw : w ∈ W) : (J i).mulVec w ∈ W := by
    have hdet : (J i)ᴴ.det ≠ 0 := by
      intro h0
      apply hGdet.ne_zero
      rw [hG i, Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul]
    have hinj : Function.Injective (J i)ᴴ.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    apply (hW _).mpr
    apply hinj
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hR i, ← hG i]
    exact (hW _).mp hw
  have htop : W = ⊤ := by
    rcases hirr W hInv with hbot | ht
    · have h := (hW v).mpr hvG
      rw [hbot, Submodule.mem_bot] at h
      exact (hv.2 h).elim
    · exact ht
  have hq : (star v ⬝ᵥ G.mulVec v) ≠ 0 := by
    intro h0
    have hp := hGp v hv.2
    simp [h0] at hp
  have hvq : star v ⬝ᵥ R.mulVec v = μ * (star v ⬝ᵥ G.mulVec v) := by
    rw [hvG, dotProduct_smul, smul_eq_mul]
  have hc : star μ = μ := by
    apply mul_right_cancel₀ hq
    calc
      star μ * (star v ⬝ᵥ G.mulVec v) = star (star v ⬝ᵥ R.mulVec v) := by
        rw [hvq, star_mul, hermitian_value hGh]
        ring
      _ = _ := (hermitian_value hRh v).trans hvq
  have hreal : (μ.re : ℂ) = μ := RCLike.conj_eq_iff_re.mp hc
  refine ⟨μ.re, ?_⟩
  rw [hreal]
  ext i j
  have hj : Pi.single j 1 ∈ W := by
    rw [htop]
    exact Submodule.mem_top
  have he := (hW _).mp hj
  rw [← Matrix.smul_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at he
  exact congrFun he i

private theorem jacobian_mulVec {d : ℕ} (f : Coordinates d → Coordinates d)
    (z v : Coordinates d) : (jacobian f z).mulVec v = fderiv ℂ f z v :=
  LinearMap.toMatrix'_mulVec (fderiv ℂ f z).toLinearMap v

theorem OMA.solution : type_of% @OMA.S_mo_222175.main := by
  intro N d X A hd hX hCompact hSimplyConnected cover pair
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let a₀ := pair.baseChart
  let z₀ := pair.baseCoord
  have ha₀ : a₀ ∈ A := pair.baseChart_mem
  have hz₀ : z₀ ∈ a₀.param.source := pair.baseCoord_mem
  let Stab := {u : pair.unitaryLift // pair.action u (a₀.param z₀) = a₀.param z₀}
  let J (u : Stab) := jacobian (coordinateMap a₀ a₀ (pair.action u.val)) z₀
  have hdom (u : Stab) : z₀ ∈ coordinateDomain a₀ a₀ (pair.action u.val) := by
    exact ⟨hz₀, u.property.symm ▸ a₀.param.map_source hz₀⟩
  have hfix (u : Stab) : coordinateMap a₀ a₀ (pair.action u.val) z₀ = z₀ := by
    unfold coordinateMap
    rw [u.property, a₀.param.left_inv hz₀]
  have hG (u : Stab) : metric a₀ z₀ = (J u)ᴴ * metric a₀ z₀ * J u := by
    have h := ((pair.isometric u.val).2.2 a₀ ha₀ a₀ ha₀).2 z₀ (hdom u)
    dsimp only at h
    rw [hfix u] at h
    exact h
  have hR (u : Stab) : ricci a₀ z₀ = (J u)ᴴ * ricci a₀ z₀ * J u := by
    have h := ricci_covariance (pair.isometric u.val) ha₀ ha₀ (hdom u)
    dsimp only at h
    rw [hfix u] at h
    exact h
  obtain ⟨c, hc⟩ := invariant_scalar (metric a₀ z₀) (ricci a₀ z₀) J
    (metric_unit a₀ hz₀) (a₀.positive z₀ hz₀).1
    (mixedHessian_hermitian (ricciPotential_smooth a₀ hz₀))
    (a₀.positive z₀ hz₀).2 hG hR (by
      intro W hW
      apply pair.irreducible_isotropy W
      intro u hu v hv
      exact (jacobian_mulVec _ _ _) ▸ hW ⟨u, hu⟩ v hv)
  refine ⟨c, fun a ha => ⟨⟨fubiniStudyPotential a.lift, ?_, fun _ _ => rfl⟩, ?_⟩⟩
  · intro z hz
    exact (potential_smooth a hz).contDiffWithinAt
  · intro z hz
    obtain ⟨u, hu⟩ := pair.transitive (a.param z) (a₀.param z₀)
    have hd : z ∈ coordinateDomain a a₀ (pair.action u) :=
      ⟨hz, hu.symm ▸ a₀.param.map_source hz₀⟩
    have hw : coordinateMap a a₀ (pair.action u) z = z₀ := by
      unfold coordinateMap
      rw [hu, a₀.param.left_inv hz₀]
    have hg := ((pair.isometric u).2.2 a ha a₀ ha₀).2 z hd
    have hr := ricci_covariance (pair.isometric u) ha ha₀ hd
    dsimp only at hg hr
    rw [hw] at hg hr
    rw [hr, hc, Matrix.mul_smul, Matrix.smul_mul, ← hg]
