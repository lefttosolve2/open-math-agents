import OMAStatements.S_mo_299041

open OMA.S_mo_299041
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal InnerProductSpace

namespace MO299041

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

noncomputable def D (v : V n) (f : V n → ℝ) (x : V n) : ℝ := fderiv ℝ f x v

lemma grad_apply (f : V n → ℝ) (x v : V n) :
    inner ℝ (gradient f x) v = D v f x := by
  change inner ℝ ((InnerProductSpace.toDual ℝ (V n)).symm (fderiv ℝ f x)) v = _
  exact congrArg (fun L : V n →L[ℝ] ℝ => L v)
    ((InnerProductSpace.toDual ℝ (V n)).apply_symm_apply (fderiv ℝ f x))

lemma grad_cont {f : V n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (V n)).symm.continuous.comp (hf.continuous_fderiv (by simp))

lemma grad_supp {f : V n → ℝ} : tsupport (gradient f) ⊆ tsupport f := by
  apply (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
  intro x hx hz
  apply hx
  change (InnerProductSpace.toDual ℝ (V n)).symm (fderiv ℝ f x) = 0
  rw [hz, map_zero]

lemma D_cont {f : V n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : V n) : Continuous (D v f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

lemma D_supp {f : V n → ℝ} (v : V n) : tsupport (D v f) ⊆ tsupport f := by
  apply (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
  intro x hx hz
  exact hx (by simp [D, hz])

lemma mixed {f : V n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x a b : V n) :
    D b (D a f) x = D a (D b f) x := by
  have hd := (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have h (u v : V n) : D u (D v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
    have H := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt)
    exact congrArg (fun L : V n →L[ℝ] ℝ => L u) H.fderiv
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness, if_pos (show IsRCLikeNormedField ℝ from inferInstance)]
    rw [← WithTop.coe_ofNat (α := ℕ∞) 2, WithTop.coe_le_coe]
    exact le_top)).eq b a

noncomputable def rot (a b : V n) (g : V n → ℝ) (x : V n) : V n :=
  D b g x • a - D a g x • b

lemma rot_cont {g : V n → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b : V n) :
    Continuous (rot a b g) :=
  ((D_cont hg b).smul continuous_const).sub ((D_cont hg a).smul continuous_const)

lemma rot_supp {g : V n → ℝ} (a b : V n) : tsupport (rot a b g) ⊆ tsupport g := by
  refine closure_minimal (s := Function.support (rot a b g)) ?_ (show IsClosed (tsupport g) from isClosed_closure)
  intro x hx
  by_contra hxg
  have h (v : V n) : D v g x = 0 := by
    by_contra hn
    exact hxg (D_supp v (subset_closure hn))
  exact hx (by simp [rot, h])

lemma pairing_integrable {μ : Measure (V n)} {F W : V n → V n}
    (hF : Integrable F μ) (hW : Continuous W) {C : ℝ} (hC : ∀ x, ‖W x‖ ≤ C) :
    Integrable (fun x => inner ℝ (F x) (W x)) μ := by
  apply (hF.norm.mul_const C).mono' (hF.aestronglyMeasurable.inner hW.aestronglyMeasurable)
  exact ae_of_all _ fun x => (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))

lemma pairing_bound {μ : Measure (V n)} {F W : V n → V n}
    (hF : Integrable F μ) (hW : Continuous W) {C : ℝ} (hC : ∀ x, ‖W x‖ ≤ C) :
    ‖∫ x, inner ℝ (F x) (W x) ∂μ‖ ≤ C * ∫ x, ‖F x‖ ∂μ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [mul_comm C, ← integral_mul_const]
  exact integral_mono_ae (pairing_integrable hF hW hC).norm (hF.norm.mul_const C)
    (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)))

noncomputable def pairing {μ : Measure (V n)} (W : V n → V n) (hW : Continuous W)
    (hB : ∃ C, ∀ x, ‖W x‖ ≤ C) : Lp (V n) 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun F => ∫ x, inner ℝ (F x) (W x) ∂μ
      map_add' := by
        intro F G
        obtain ⟨C, hC⟩ := hB
        rw [← integral_add (pairing_integrable (L1.integrable_coeFn F) hW hC)
          (pairing_integrable (L1.integrable_coeFn G) hW hC)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add F G] with x hx
        rw [hx, Pi.add_apply, inner_add_left]
      map_smul' := by
        intro r F
        simp only [RingHom.id_apply]
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r F] with x hx
        rw [hx, Pi.smul_apply, real_inner_smul_left, smul_eq_mul] }
    hB.choose (fun F => by
      rw [L1.norm_eq_integral_norm]
      exact pairing_bound (L1.integrable_coeFn F) hW hB.choose_spec)

lemma curl_zero {Ω : Set (V n)} {u : V n → ℝ} {Du : V n → V n}
    (hu : MemW110 Ω u Du) {g : V n → ℝ} (hg : IsTestFunction Ω g) (a b : V n) :
    ∫ x in Ω, inner ℝ (Du x) (rot a b g x) = 0 := by
  obtain ⟨_, hDu, f, hf, _, hlim⟩ := hu
  have hc := rot_cont hg.1 a b
  have hs : HasCompactSupport (rot a b g) :=
    hg.2.1.of_isClosed_subset isClosed_closure (rot_supp a b)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  have hfint (k : ℕ) : Integrable (gradient (f k)) (volume.restrict Ω) :=
    ((grad_cont (hf k).1).integrable_of_hasCompactSupport
      ((hf k).2.1.of_isClosed_subset isClosed_closure grad_supp)).integrableOn
  have hz (k : ℕ) : ∫ x in Ω, inner ℝ (gradient (f k) x) (rot a b g x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have hcont (v : V n) : ContDiff ℝ (⊤ : ℕ∞) (D v (f k)) :=
        ((hf k).1.fderiv_right (by simp)).clm_apply contDiff_const
      have hbi (v w : V n) :
          ∫ x, D v (f k) x * D w g x = - ∫ x, D w (D v (f k)) x * g x := by
        apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        · exact ((D_cont (hcont v) w).mul hg.1.continuous).integrable_of_hasCompactSupport
            hg.2.1.mul_left
        · exact (((hcont v).continuous).mul (D_cont hg.1 w)).integrable_of_hasCompactSupport
            ((show HasCompactSupport (D w g) from hg.2.1.of_isClosed_subset isClosed_closure (D_supp w)).mul_left)
        · exact (((hcont v).continuous).mul hg.1.continuous).integrable_of_hasCompactSupport
            hg.2.1.mul_left
        · exact fun x _ => (hcont v).differentiable (by simp) x
        · exact fun x _ => hg.1.differentiable (by simp) x
      simp only [rot, inner_sub_right, real_inner_smul_right, grad_apply]
      simp_rw [mul_comm (D b g _), mul_comm (D a g _)]
      rw [integral_sub]
      · rw [hbi, hbi]
        simp_rw [mixed (hf k).1 _ b a]
        ring
      · exact ((D_cont (hf k).1 a).mul (D_cont hg.1 b)).integrable_of_hasCompactSupport
          ((show HasCompactSupport (D b g) from hg.2.1.of_isClosed_subset isClosed_closure (D_supp b)).mul_left)
      · exact ((D_cont (hf k).1 b).mul (D_cont hg.1 a)).integrable_of_hasCompactSupport
          ((show HasCompactSupport (D a g) from hg.2.1.of_isClosed_subset isClosed_closure (D_supp a)).mul_left)
    · intro x hx
      have he : rot a b g x = 0 := by
        by_contra hn
        exact hx (hg.2.2 (rot_supp a b (subset_closure hn)))
      simp [he]
  have hreal : Tendsto (fun k => (∫⁻ x in Ω, ‖gradient (f k) x - Du x‖ₑ).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have hbound (k : ℕ) : ‖∫ x in Ω, inner ℝ (Du x) (rot a b g x)‖ ≤
      C * (∫⁻ x in Ω, ‖gradient (f k) x - Du x‖ₑ).toReal := by
    have hh := pairing_bound ((hfint k).sub hDu) hc hC
    simp only [Pi.sub_apply, inner_sub_left] at hh
    rw [integral_sub (pairing_integrable (hfint k) hc hC)
      (pairing_integrable hDu hc hC), hz, zero_sub, norm_neg] at hh
    have heq : (∫ x in Ω, ‖gradient (f k) x - Du x‖) =
        (∫⁻ x in Ω, ‖gradient (f k) x - Du x‖ₑ).toReal :=
      integral_norm_eq_lintegral_enorm (μ := volume.restrict Ω)
        (f := fun x => gradient (f k) x - Du x) ((hfint k).sub hDu).aestronglyMeasurable
    rw [← heq]
    exact hh
  have hh := le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_nhds.mul hreal) hbound
  simpa using hh

noncomputable def bump (n : ℕ) : ContDiffBump (0 : V n) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def base (v : V n) (x : V n) : ℝ :=
  inner ℝ v x * bump n x

lemma base_smooth (v : V n) : ContDiff ℝ (⊤ : ℕ∞) (base v) :=
  ((innerSL ℝ v).contDiff).mul (bump n).contDiff

lemma base_zero (v x : V n) (hx : 1 < ‖x‖) : base v x = 0 := by
  have hb : bump n x = 0 := by
    by_contra h
    have hh := (bump n).support_eq ▸ (show x ∈ Function.support (bump n : V n → ℝ) from h)
    exact (not_lt_of_ge hx.le) (by simpa [bump, Metric.mem_ball, dist_zero_right] using hh)
  simp [base, hb]

lemma base_inner (v x : V n) (hx : ‖x‖ < 1 / 2) : gradient (base v) x = v := by
  have he : base v =ᶠ[𝓝 x] fun y => inner ℝ v y := by
    have hh : ball (0 : V n) (1 / 2) ∈ 𝓝 x :=
      isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    filter_upwards [hh] with y hy
    have hb := (bump n).one_of_mem_closedBall
      (show y ∈ closedBall (0 : V n) (bump n).rIn from ball_subset_closedBall hy)
    simp [base, hb]
  apply ext_inner_right ℝ
  intro w
  rw [grad_apply, D, he.fderiv_eq]
  change fderiv ℝ (⇑(innerSL ℝ v)) x w = _
  rw [(innerSL ℝ v).hasFDerivAt.fderiv]
  rfl

lemma base_supp (v : V n) : tsupport (base v) ⊆ closedBall 0 1 := by
  refine closure_minimal (s := Function.support (base v)) ?_ isClosed_closedBall
  intro x hx
  by_contra h
  exact hx (base_zero v x (by simpa [Metric.mem_closedBall, dist_zero_right] using h))

noncomputable def err (a b : V n) (x : V n) : V n :=
  gradient (base a) x - rot a b (base b) x

lemma err_zero {a b : V n} (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (x : V n) (hx : ‖x‖ < 1 / 2 ∨ 1 < ‖x‖) : err a b x = 0 := by
  rcases hx with hx | hx
  · have hab' : inner ℝ b a = 0 := by rwa [real_inner_comm]
    simp [err, rot, ← grad_apply, base_inner a x hx, base_inner b x hx, hb, hab']
  · have he (v : V n) : gradient (base v) x = 0 := by
      by_contra hn
      have hh := base_supp v (grad_supp (subset_closure hn))
      exact (not_le_of_gt hx) (by simpa [Metric.mem_closedBall, dist_zero_right] using hh)
    simp [err, rot, ← grad_apply, he]

lemma err_bound (a b : V n) : ∃ C, 0 ≤ C ∧ ∀ x, ‖err a b x‖ ≤ C := by
  have hc : Continuous (err a b) := (grad_cont (base_smooth a)).sub (rot_cont (base_smooth b) a b)
  have hs : HasCompactSupport (err a b) :=
    (show HasCompactSupport (gradient (base a)) from
      (isCompact_closedBall (0 : V n) 1).of_isClosed_subset isClosed_closure
        (grad_supp.trans (base_supp a))).sub
    (show HasCompactSupport (rot a b (base b)) from
      (isCompact_closedBall (0 : V n) 1).of_isClosed_subset isClosed_closure
        ((rot_supp a b).trans (base_supp b)))
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

noncomputable def scale (R : ℝ) (j : ℕ) : ℝ := (3 : ℝ)^j / R

noncomputable def rescale (c v : V n) (R : ℝ) (j : ℕ) (x : V n) : ℝ :=
  (scale R j)⁻¹ * base v (scale R j • (x - c))

lemma rescale_smooth (c v : V n) (R : ℝ) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (rescale c v R j) :=
  contDiff_const.mul ((base_smooth v).comp ((contDiff_id.sub contDiff_const).const_smul _))

lemma rescale_D {R : ℝ} (hR : 0 < R) (c v x w : V n) (j : ℕ) :
    D w (rescale c v R j) x = D w (base v) (scale R j • (x - c)) := by
  have hp : 0 < scale R j := div_pos (by positivity) hR
  have h₁ := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).const_smul (scale R j)
  have h₂ := ((base_smooth v).differentiable (by simp) _).hasFDerivAt.comp x h₁
  have h₃ : HasFDerivAt (rescale c v R j) _ x := h₂.const_mul (scale R j)⁻¹
  rw [D, h₃.fderiv]
  simp [D, smul_eq_mul, ← mul_assoc, hp.ne']

noncomputable def tests (c v : V n) (R : ℝ) (k : ℕ) (x : V n) : ℝ :=
  ∑ j ∈ Finset.range k, rescale c v R j x

lemma tests_D {R : ℝ} (hR : 0 < R) (c v x w : V n) (k : ℕ) :
    D w (tests c v R k) x = ∑ j ∈ Finset.range k,
      D w (base v) (scale R j • (x - c)) := by
  have hf := HasFDerivAt.fun_sum (u := Finset.range k) (fun j _ =>
    ((rescale_smooth c v R j).differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (fun y => ∑ j ∈ Finset.range k, rescale c v R j y) x w = _
  rw [hf.fderiv, sum_apply]
  exact Finset.sum_congr rfl fun j _ => rescale_D hR c v x w j

lemma tests_ok {Ω : Set (V n)} {c : V n} {R : ℝ} (hR : 0 < R)
    (hs : closedBall c R ⊆ Ω) (v : V n) (k : ℕ) :
    IsTestFunction Ω (tests c v R k) := by
  have ht : tsupport (tests c v R k) ⊆ closedBall c R := by
    refine closure_minimal (s := Function.support (tests c v R k)) ?_ isClosed_closedBall
    intro x hx
    by_contra hh
    have hd : R < ‖x - c‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hh
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    have hj : 1 ≤ (3 : ℝ)^j := one_le_pow₀ (by norm_num)
    have hp : 0 < scale R j := div_pos (by positivity) hR
    have he : 1 < ‖scale R j • (x - c)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, scale, div_mul_eq_mul_div, lt_div_iff₀ hR]
      nlinarith
    simp [rescale, base_zero v _ he]
  exact ⟨ContDiff.sum (fun j _ => rescale_smooth c v R j),
    (isCompact_closedBall c R).of_isClosed_subset isClosed_closure ht, ht.trans hs⟩

lemma tests_center {R : ℝ} (hR : 0 < R) (c a : V n) (ha : ‖a‖ = 1) (k : ℕ) :
    inner ℝ a (gradient (tests c a R k) c) = (k : ℝ) := by
  rw [real_inner_comm, grad_apply, tests_D hR]
  simp [← grad_apply, base_inner, ha]

lemma tests_err {R : ℝ} (hR : 0 < R) (c a b : V n)
    (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    ∃ C, ∀ k x, ‖gradient (tests c a R k) x - rot a b (tests c b R k) x‖ ≤ C := by
  classical
  obtain ⟨C, hC0, hC⟩ := err_bound a b
  refine ⟨C, fun k x => ?_⟩
  have he : gradient (tests c a R k) x - rot a b (tests c b R k) x =
      ∑ j ∈ Finset.range k, err a b (scale R j • (x - c)) := by
    apply ext_inner_right ℝ
    intro w
    simp only [err, rot, inner_sub_left, real_inner_smul_left, grad_apply, tests_D hR,
      sum_inner, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [he]
  have hstep (i j : ℕ) (hij : i < j) :
      3 * ‖scale R i • (x - c)‖ ≤ ‖scale R j • (x - c)‖ := by
    have hp (l : ℕ) : 0 < scale R l := div_pos (by positivity) hR
    simp only [norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (hp i), abs_of_pos (hp j)]
    unfold scale
    have hh := pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hij
    rw [pow_succ] at hh
    have hz := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh hR.le)
      (norm_nonneg (x - c))
    calc
      3 * ((3 : ℝ)^i / R * ‖x - c‖) = ((3 : ℝ)^i * 3 / R) * ‖x - c‖ := by ring
      _ ≤ _ := hz
  have hout (i : ℕ) (hi : err a b (scale R i • (x - c)) ≠ 0) :
      1 / 2 ≤ ‖scale R i • (x - c)‖ ∧ ‖scale R i • (x - c)‖ ≤ 1 := by
    constructor <;> by_contra! h
    · exact hi (err_zero hb hab _ (Or.inl h))
    · exact hi (err_zero hb hab _ (Or.inr h))
  have hnot (i j : ℕ) (hij : i < j) (hi : err a b (scale R i • (x - c)) ≠ 0)
      (hj : err a b (scale R j • (x - c)) ≠ 0) : False := by
    have h₁ := (hout i hi).1
    have h₂ := (hout j hj).2
    have h₃ := hstep i j hij
    linarith
  by_cases hx : ∃ i ∈ Finset.range k, err a b (scale R i • (x - c)) ≠ 0
  · obtain ⟨i, hi, hni⟩ := hx
    rw [Finset.sum_eq_single i (fun j _ hj => by
      by_contra hn
      rcases lt_or_gt_of_ne hj with h | h
      · exact hnot j i h hn hni
      · exact hnot i j h hni hn) (fun hh => (hh hi).elim)]
    exact hC _
  · rw [Finset.sum_eq_zero (fun j hj => by by_contra hn; exact hx ⟨j, hj, hn⟩), norm_zero]
    exact hC0

set_option maxHeartbeats 1000000 in
lemma pairing_large {Ω : Set (V n)} (hΩ : IsOpen Ω) {c : V n} {R : ℝ} (hR : 0 < R)
    (hs : closedBall c R ⊆ Ω) (a : V n) (ha : ‖a‖ = 1)
    (T : ℕ → Lp (V n) 1 (volume.restrict Ω) →L[ℝ] ℝ)
    (hT : ∀ k F, T k F = ∫ x in Ω, inner ℝ (F x) (gradient (tests c a R k) x)) :
    ¬ ∃ C, ∀ k, ‖T k‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (C + 1)
  let W := gradient (tests c a R k)
  have hc : Continuous W := grad_cont (tests_ok hR hs a k).1
  let A := Ω ∩ {x | C + 1 < inner ℝ a (W x)}
  have hA : IsOpen A := hΩ.inter (isOpen_lt continuous_const (continuous_const.inner hc))
  have hAc : c ∈ A := ⟨hs (mem_closedBall_self hR.le), by
    change C + 1 < inner ℝ a (gradient (tests c a R k) c)
    rw [tests_center hR c a ha]
    exact hk⟩
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.mp hA c hAc
  let B := ball c r
  let μ : Measure (V n) := volume.restrict Ω
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hBΩ : B ⊆ Ω := fun x hx => (hrA hx).1
  have hμ : μ B = volume B := by rw [Measure.restrict_apply hB, inter_eq_left.mpr hBΩ]
  have hfin : μ B ≠ ∞ := by
    rw [hμ]
    exact ((measure_mono (ball_subset_closedBall : B ⊆ closedBall c r)).trans_lt
      (isCompact_closedBall c r).measure_lt_top).ne
  have hp : 0 < μ.real B := ENNReal.toReal_pos
    (by rw [hμ]; exact (isOpen_ball.measure_pos volume ⟨c, mem_ball_self hr⟩).ne') hfin
  let f : V n → V n := B.indicator (fun _ => a)
  have hf : Integrable f μ := (integrable_indicator_iff hB).2 (integrableOn_const hfin)
  have hLp := memLp_one_iff_integrable.mpr hf
  let F := hLp.toLp f
  have hF : (F : V n → V n) =ᵐ[μ] f := hLp.coeFn_toLp
  have hreal : (μ.restrict B).real univ = μ.real B := by
    simp only [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hnorm : ‖F‖ = μ.real B := by
    rw [L1.norm_eq_integral_norm]
    calc
      (∫ x, ‖F x‖ ∂μ) = ∫ x, B.indicator (fun _ : V n => (1 : ℝ)) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hF] with x hx
        rw [hx]
        by_cases h : x ∈ B <;> simp [f, h, ha]
      _ = μ.real B := by rw [integral_indicator hB, integral_const, hreal]; simp
  have hval : T k F = ∫ x in B, inner ℝ a (W x) ∂μ := by
    rw [hT, ← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    change inner ℝ (F x) (W x) = _
    rw [hx]
    by_cases h : x ∈ B <;> simp [f, h]
  have hWcompact : HasCompactSupport W :=
    (tests_ok hR hs a k).2.1.of_isClosed_subset isClosed_closure grad_supp
  have hWi : Integrable (fun x => inner ℝ a (W x)) (μ.restrict B) := by
    have hh : HasCompactSupport (fun x => inner ℝ a (W x)) :=
      hWcompact.comp_left (g := fun w => inner ℝ a w) (by simp)
    exact (continuous_const.inner hc).integrable_of_hasCompactSupport hh
  have hlower : (C + 1) * μ.real B ≤ T k F := by
    rw [hval, mul_comm, ← hreal, ← smul_eq_mul, ← integral_const]
    have hi : Integrable (fun _ : V n => C + 1) (μ.restrict B) :=
      integrableOn_const (C := C + 1) hfin
    apply integral_mono_ae hi hWi
    filter_upwards [ae_restrict_mem hB] with x hx
    exact (hrA hx).2.le
  have hu := (T k).le_opNorm F
  rw [hnorm] at hu
  have hu' := le_trans hu (mul_le_mul_of_nonneg_right (hC k) hp.le)
  have ht : T k F ≤ ‖T k F‖ := le_abs_self _
  nlinarith

end MO299041

open MO299041 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_299041.main := by
  intro n hn Ω hΩ hcon _ _
  obtain ⟨c, hc⟩ := hcon.nonempty
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hΩ c hc
  let R := r / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hs : closedBall c R ⊆ Ω := (closedBall_subset_ball (by dsimp [R]; linarith)).trans hrs
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  let a := B i
  let b := B j
  have ha : ‖a‖ = 1 := B.orthonormal.norm_eq_one i
  have hb : ‖b‖ = 1 := B.orthonormal.norm_eq_one j
  have hab : inner ℝ a b = 0 := B.orthonormal.inner_eq_zero (by intro h; have := congrArg Fin.val h; contradiction)
  by_contra h
  push Not at h
  let μ : Measure (V n) := volume.restrict Ω
  let W := fun k => gradient (tests c a R k)
  have hW (k : ℕ) : Continuous (W k) := grad_cont (tests_ok hR hs a k).1
  let T (k : ℕ) : Lp (V n) 1 μ →L[ℝ] ℝ := pairing (W k) (hW k)
    ((hW k).bounded_above_of_compact_support
      ((tests_ok hR hs a k).2.1.of_isClosed_subset isClosed_closure grad_supp))
  have hT (k : ℕ) (F : Lp (V n) 1 μ) :
      T k F = ∫ x in Ω, inner ℝ (F x) (W k x) := rfl
  apply pairing_large hΩ hR hs a ha T hT
  apply banach_steinhaus
  intro F
  obtain ⟨u, Du, hu, he⟩ := h F (L1.integrable_coeFn F)
  obtain ⟨C, hC⟩ := tests_err hR c a b hb hab
  refine ⟨C * ∫ x in Ω, ‖Du x‖, fun k => ?_⟩
  let Z := rot a b (tests c b R k)
  have hZ : Continuous Z := rot_cont (tests_ok hR hs b k).1 a b
  have hz : ∫ x in Ω, inner ℝ (Du x) (Z x) = 0 :=
    curl_zero hu (tests_ok hR hs b k) a b
  obtain ⟨C₁, hC₁⟩ := (hW k).bounded_above_of_compact_support
    (show HasCompactSupport (W k) from
      (tests_ok hR hs a k).2.1.of_isClosed_subset isClosed_closure grad_supp)
  obtain ⟨C₂, hC₂⟩ := hZ.bounded_above_of_compact_support
    (show HasCompactSupport Z from
      (tests_ok hR hs b k).2.1.of_isClosed_subset isClosed_closure (rot_supp a b))
  have hh := pairing_bound hu.2.1 ((hW k).sub hZ) (hC k)
  simp only [Pi.sub_apply, inner_sub_right] at hh
  rw [integral_sub (pairing_integrable hu.2.1 (hW k) hC₁)
    (pairing_integrable hu.2.1 hZ hC₂), hz, sub_zero] at hh
  rw [hT]
  have he' := he (tests c a R k) (tests_ok hR hs a k)
  rw [he', norm_neg] at hh
  exact hh
