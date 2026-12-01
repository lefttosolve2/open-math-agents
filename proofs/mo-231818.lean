import OMAStatements.S_mo_231818
import Mathlib

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace W212H

open OMA.S_mo_231818

noncomputable def Kzz (a z : ℝ) : ℝ := (z ^ 2 / a ^ 2 - 1 / a) * K a z

lemma K_cont (a : ℝ) : Continuous (K a) := by
  rcases le_or_gt a 0 with ha | ha
  · have : K a = fun _ => 0 := by
      funext z; unfold K
      rw [Real.sqrt_eq_zero'.mpr (by nlinarith [Real.pi_pos]), div_zero]
    rw [this]; exact continuous_const
  · unfold K; fun_prop

lemma Kzz_cont (a : ℝ) : Continuous (Kzz a) := by
  unfold Kzz; exact (by fun_prop : Continuous fun z : ℝ => z ^ 2 / a ^ 2 - 1 / a).mul (K_cont a)

lemma hK_z {a : ℝ} (ha : 0 < a) (z : ℝ) : HasDerivAt (K a) (-(z / a) * K a z) z := by
  have h1 : HasDerivAt (fun z : ℝ => -(z ^ 2) / (2 * a)) (-(2 * z) / (2 * a)) z := by
    have := ((hasDerivAt_pow 2 z).neg).div_const (2 * a)
    refine this.congr_deriv ?_
    simp
  have h2 := (h1.exp).div_const (Real.sqrt (2 * Real.pi * a))
  refine h2.congr_deriv ?_
  unfold K
  field_simp

lemma hKz_z {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (fun z => -(z / a) * K a z) (Kzz a z) z := by
  have h1 : HasDerivAt (fun z : ℝ => -(z / a)) (-(1 / a)) z :=
    ((hasDerivAt_id' z).div_const a).neg
  have := h1.mul (hK_z ha z)
  refine this.congr_deriv ?_
  unfold Kzz; field_simp; ring

lemma hK_a {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (fun a => K a z) (1 / 2 * Kzz a z) a := by
  have hpa : 0 < 2 * Real.pi * a := by positivity
  have h1 : HasDerivAt (fun a : ℝ => -(z ^ 2) / (2 * a)) (z ^ 2 / (2 * a ^ 2)) a := by
    have h0 : HasDerivAt (fun a : ℝ => 2 * a) 2 a := by
      simpa using (hasDerivAt_id' a).const_mul 2
    have := (hasDerivAt_const a (-(z ^ 2))).div h0 (by positivity : (2 * a) ≠ 0)
    refine this.congr_deriv ?_
    field_simp
    ring
  have h2 : HasDerivAt (fun a : ℝ => Real.sqrt (2 * Real.pi * a))
      (2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) a := by
    have h0 : HasDerivAt (fun a : ℝ => 2 * Real.pi * a) (2 * Real.pi) a := by
      simpa using (hasDerivAt_id' a).const_mul (2 * Real.pi)
    exact h0.sqrt hpa.ne'
  have h3 := (h1.exp).div h2 (Real.sqrt_pos.mpr hpa).ne'
  unfold K
  refine h3.congr_deriv ?_
  unfold Kzz K
  have hs : Real.sqrt (2 * Real.pi * a) ^ 2 = 2 * Real.pi * a := Real.sq_sqrt hpa.le
  have hs0 : 0 < Real.sqrt (2 * Real.pi * a) := Real.sqrt_pos.mpr hpa
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring


lemma ibp0 {u u' v v' : ℝ → ℝ} (hu : ∀ y, HasDerivAt u (u' y) y) (hv : ∀ y, HasDerivAt v (v' y) y)
    (huc : Continuous u) (hu'c : Continuous u') (hvc : Continuous v) (hv'c : Continuous v')
    (hus : HasCompactSupport u) (hu's : HasCompactSupport u') :
    ∫ y, u' y * v y = - ∫ y, u y * v' y := by
  have hi1 : Integrable (fun y => u' y * v y) :=
    (hu'c.mul hvc).integrable_of_hasCompactSupport (hu's.mul_right)
  have hi2 : Integrable (fun y => u y * v' y) :=
    (huc.mul hv'c).integrable_of_hasCompactSupport (hus.mul_right)
  have hi3 : Integrable (fun y => u y * v y) :=
    (huc.mul hvc).integrable_of_hasCompactSupport (hus.mul_right)
  have := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun y => u y * v y)
    (f' := fun y => u' y * v y + u y * v' y) (fun y => (hu y).mul (hv y)) (hi1.add hi2) hi3
  rw [integral_add hi1 hi2] at this
  linarith

lemma supp_deriv (g : ℝ → ℝ) (m r : ℝ) (h : ∀ y, g y ≠ 0 → |y - m| ≤ r) :
    ∀ y, deriv g y ≠ 0 → |y - m| ≤ r := by
  intro y hy
  by_contra hc
  rw [not_le] at hc
  apply hy
  have hU : IsOpen {z : ℝ | r < |z - m|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have hev : g =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hc] with z hz
    by_contra h2
    have := h z h2
    have hz : r < |z - m| := hz
    linarith
  rw [hev.deriv_eq]
  simp

lemma cs_of (g : ℝ → ℝ) (m r : ℝ) (h : ∀ y, g y ≠ 0 → |y - m| ≤ r) : HasCompactSupport g := by
  apply HasCompactSupport.intro (isCompact_closedBall m r)
  intro y hy
  by_contra h2
  apply hy
  rw [Metric.mem_closedBall, Real.dist_eq]
  exact h y h2

noncomputable def bb : ℝ → ℝ :=
  ((⟨1/4, 1/2, by norm_num, by norm_num⟩ : ContDiffBump (0:ℝ)) : ℝ → ℝ)

noncomputable def cc : ℝ → ℝ :=
  ((⟨1/8, 1/4, by norm_num, by norm_num⟩ : ContDiffBump (1/2:ℝ)) : ℝ → ℝ)

lemma bb_smooth : ContDiff ℝ ∞ bb := ContDiffBump.contDiff _
lemma cc_smooth : ContDiff ℝ ∞ cc := ContDiffBump.contDiff _

lemma bb_supp : ∀ y, bb y ≠ 0 → |y - 0| ≤ 1/2 := by
  intro y hy
  have : y ∈ Function.support bb := hy
  unfold bb at this
  rw [ContDiffBump.support_eq, Metric.mem_ball, Real.dist_eq] at this
  exact this.le

lemma cc_supp' : ∀ t, cc t ≠ 0 → |t - 1/2| < 1/4 := by
  intro y hy
  have : y ∈ Function.support cc := hy
  unfold cc at this
  rw [ContDiffBump.support_eq, Metric.mem_ball, Real.dist_eq] at this
  exact this

lemma cc_supp : ∀ t, cc t ≠ 0 → |t - 1/2| ≤ 1/4 := fun t ht => (cc_supp' t ht).le

lemma bb_one : bb =ᶠ[𝓝 0] 1 := ContDiffBump.eventuallyEq_one _

lemma cc_half : cc (1/2) = 1 := ContDiffBump.one_of_mem_closedBall _ (by simp)

lemma cc_quarter : cc (1/4) = 0 := by
  by_contra h
  have := cc_supp' _ h
  rw [abs_lt] at this
  norm_num at this

lemma bb1_supp : ∀ y, deriv bb y ≠ 0 → |y - 0| ≤ 1/2 := supp_deriv _ _ _ bb_supp
lemma bb2_supp : ∀ y, deriv (deriv bb) y ≠ 0 → |y - 0| ≤ 1/2 := supp_deriv _ _ _ bb1_supp
lemma cc1_supp : ∀ t, deriv cc t ≠ 0 → |t - 1/2| ≤ 1/4 := supp_deriv _ _ _ cc_supp

lemma bb1_smooth : ContDiff ℝ ∞ (deriv bb) := (contDiff_infty_iff_deriv.mp bb_smooth).2
lemma bb2_smooth : ContDiff ℝ ∞ (deriv (deriv bb)) := (contDiff_infty_iff_deriv.mp bb1_smooth).2
lemma cc1_smooth : ContDiff ℝ ∞ (deriv cc) := (contDiff_infty_iff_deriv.mp cc_smooth).2

lemma hasDeriv_of_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (y : ℝ) : HasDerivAt g (deriv g y) y :=
  ((hg.differentiable (by simp)) y).hasDerivAt


noncomputable def rho (y t : ℝ) : ℝ := bb y * deriv cc t - 1 / 2 * deriv (deriv bb) y * cc t

noncomputable def D (T x t y : ℝ) : ℝ :=
  deriv cc t * K (T - t) (x - y) - 1 / 2 * cc t * Kzz (T - t) (x - y)

lemma hv_deriv {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (fun y => K a (x - y)) ((x - y) / a * K a (x - y)) y := by
  have := (hK_z ha (x - y)).comp y ((hasDerivAt_id' y).const_sub x)
  refine this.congr_deriv ?_
  ring

lemma hw_deriv {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (fun y => (x - y) / a * K a (x - y)) (Kzz a (x - y)) y := by
  have := ((hKz_z ha (x - y)).comp y ((hasDerivAt_id' y).const_sub x)).neg
  have h2 : HasDerivAt (fun y => (x - y) / a * K a (x - y)) (-(Kzz a (x - y) * (-1))) y := by
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    show (x - z) / a * K a (x - z) = -(-((x - z) / a) * K a (x - z))
    ring
  refine h2.congr_deriv ?_
  ring

lemma hI {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ y, deriv (deriv bb) y * K a (x - y) = ∫ y, bb y * Kzz a (x - y) := by
  have cv : Continuous (fun y => K a (x - y)) := (K_cont a).comp (continuous_const.sub continuous_id)
  have cw : Continuous (fun y => (x - y) / a * K a (x - y)) :=
    ((continuous_const.sub continuous_id).div_const a).mul cv
  have cz : Continuous (fun y => Kzz a (x - y)) :=
    (Kzz_cont a).comp (continuous_const.sub continuous_id)
  rw [ibp0 (u := deriv bb) (u' := deriv (deriv bb)) (v := fun y => K a (x - y))
    (v' := fun y => (x - y) / a * K a (x - y)) (hasDeriv_of_smooth bb1_smooth)
    (hv_deriv ha x) bb1_smooth.continuous bb2_smooth.continuous cv cw
    (cs_of _ _ _ bb1_supp) (cs_of _ _ _ bb2_supp)]
  rw [ibp0 (u := bb) (u' := deriv bb) (v := fun y => (x - y) / a * K a (x - y))
    (v' := fun y => Kzz a (x - y)) (hasDeriv_of_smooth bb_smooth)
    (hw_deriv ha x) bb_smooth.continuous bb1_smooth.continuous cw cz
    (cs_of _ _ _ bb_supp) (cs_of _ _ _ bb1_supp)]
  ring

lemma step1 {T t : ℝ} (ha : 0 < T - t) (x : ℝ) :
    ∫ y, rho y t * K (T - t) (x - y) = ∫ y, bb y * D T x t y := by
  set a := T - t with ha_def
  have cv : Continuous (fun y => K a (x - y)) := (K_cont a).comp (continuous_const.sub continuous_id)
  have cz : Continuous (fun y => Kzz a (x - y)) :=
    (Kzz_cont a).comp (continuous_const.sub continuous_id)
  have i1 : Integrable (fun y => bb y * K a (x - y)) :=
    (bb_smooth.continuous.mul cv).integrable_of_hasCompactSupport (cs_of _ _ _ bb_supp).mul_right
  have i2 : Integrable (fun y => deriv (deriv bb) y * K a (x - y)) :=
    (bb2_smooth.continuous.mul cv).integrable_of_hasCompactSupport (cs_of _ _ _ bb2_supp).mul_right
  have i3 : Integrable (fun y => bb y * Kzz a (x - y)) :=
    (bb_smooth.continuous.mul cz).integrable_of_hasCompactSupport (cs_of _ _ _ bb_supp).mul_right
  calc ∫ y, rho y t * K a (x - y)
      = ∫ y, (deriv cc t * (bb y * K a (x - y)) - (1 / 2 * cc t) * (deriv (deriv bb) y * K a (x - y))) := by
        congr 1; funext y; unfold rho; ring
    _ = deriv cc t * (∫ y, bb y * K a (x - y)) - (1 / 2 * cc t) * ∫ y, deriv (deriv bb) y * K a (x - y) := by
        rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    _ = deriv cc t * (∫ y, bb y * K a (x - y)) - (1 / 2 * cc t) * ∫ y, bb y * Kzz a (x - y) := by
        rw [hI (by rw [ha_def]; exact ha) x]
    _ = ∫ y, (deriv cc t * (bb y * K a (x - y)) - (1 / 2 * cc t) * (bb y * Kzz a (x - y))) := by
        rw [integral_sub (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
    _ = ∫ y, bb y * D T x t y := by
        congr 1; funext y; unfold D; rw [← ha_def]; ring

lemma K_joint {a0 z0 : ℝ} (ha : 0 < a0) :
    ContinuousAt (fun q : ℝ × ℝ => K q.1 q.2) (a0, z0) := by
  unfold K
  have hpa : 0 < 2 * Real.pi * a0 := by positivity
  apply ContinuousAt.div
  · apply ContinuousAt.rexp
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simp; exact ha.ne'
  · fun_prop
  · simp only
    exact (Real.sqrt_pos.mpr hpa).ne'

lemma Kzz_joint {a0 z0 : ℝ} (ha : 0 < a0) :
    ContinuousAt (fun q : ℝ × ℝ => Kzz q.1 q.2) (a0, z0) := by
  unfold Kzz
  apply ContinuousAt.mul
  · apply ContinuousAt.sub
    · apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · simp; exact ha.ne'
    · apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · simp; exact ha.ne'
  · exact K_joint ha

lemma cc_zero_of {t : ℝ} (h : 3 / 4 < t ∨ t < 1 / 4) : cc t = 0 ∧ deriv cc t = 0 := by
  constructor
  · by_contra h2; have := cc_supp t h2; rw [abs_le] at this; rcases h with h | h <;> linarith
  · by_contra h2; have := cc1_supp t h2; rw [abs_le] at this; rcases h with h | h <;> linarith

lemma D_supp {T x t y : ℝ} (h : D T x t y ≠ 0) : 1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
  by_contra h2
  apply h
  have : 3 / 4 < t ∨ t < 1 / 4 := by
    rcases le_or_gt (1/4) t with h3 | h3
    · left; by_contra h4; exact h2 ⟨h3, not_lt.mp h4⟩
    · right; exact h3
  obtain ⟨h5, h6⟩ := cc_zero_of this
  unfold D; rw [h5, h6]; ring

lemma D_cont {T : ℝ} (hT : 1 < T) (x : ℝ) : Continuous (fun p : ℝ × ℝ => D T x p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases lt_or_ge p.1 T with h | h
  · have hp : 0 < T - p.1 := by linarith
    have e1 : ContinuousAt (fun q : ℝ × ℝ => K (T - q.1) (x - q.2)) p :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => (T - q.1, x - q.2))
        (g := fun q : ℝ × ℝ => K q.1 q.2) (K_joint hp) (by fun_prop)
    have e2 : ContinuousAt (fun q : ℝ × ℝ => Kzz (T - q.1) (x - q.2)) p :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => (T - q.1, x - q.2))
        (g := fun q : ℝ × ℝ => Kzz q.1 q.2) (Kzz_joint hp) (by fun_prop)
    have e3 : ContinuousAt (fun q : ℝ × ℝ => deriv cc q.1) p :=
      (cc1_smooth.continuous.comp continuous_fst).continuousAt
    have e4 : ContinuousAt (fun q : ℝ × ℝ => cc q.1) p :=
      (cc_smooth.continuous.comp continuous_fst).continuousAt
    unfold D
    exact (e3.mul e1).sub ((continuousAt_const.mul e4).mul e2)
  · have hU : IsOpen {q : ℝ × ℝ | 3 / 4 < q.1} := isOpen_lt continuous_const continuous_fst
    have hpU : p ∈ {q : ℝ × ℝ | 3 / 4 < q.1} := by
      show 3 / 4 < p.1; linarith
    refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [hU.mem_nhds hpU] with q hq
    have hq : 3 / 4 < q.1 := hq
    obtain ⟨h5, h6⟩ := cc_zero_of (Or.inl hq)
    unfold D; rw [h5, h6]; ring

lemma whole (g : ℝ → ℝ) (hg : ∀ t, g t ≠ 0 → 1 / 4 ≤ t ∧ t ≤ 3 / 4) :
    ∫ t in (0:ℝ)..1, g t = ∫ t, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  by_contra h
  have := hg t h
  exact ht ⟨by linarith, by linarith⟩

lemma ftc {T : ℝ} (hT : 1 < T) (x y : ℝ) : ∫ t, D T x t y = 0 := by
  rw [← whole (fun t => D T x t y) (fun t h => D_supp h)]
  have hc : Continuous (fun t => D T x t y) :=
    (D_cont hT x).comp (by fun_prop : Continuous fun t : ℝ => (t, y))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => cc t * K (T - t) (x - y))
    (fun t ht => ?_) (hc.intervalIntegrable 0 1)]
  · have h0 : cc 0 = 0 := (cc_zero_of (Or.inr (by norm_num))).1
    have h1 : cc 1 = 0 := (cc_zero_of (Or.inl (by norm_num))).1
    simp only [h0, h1]; ring
  · rw [uIcc_of_le zero_le_one] at ht
    have ha : 0 < T - t := by linarith [ht.2]
    have := (hasDeriv_of_smooth cc_smooth t).mul
      ((hK_a ha (x - y)).comp t ((hasDerivAt_id' t).const_sub T))
    refine this.congr_deriv ?_
    show deriv cc t * K (T - t) (x - y) + cc t * (1 / 2 * Kzz (T - t) (x - y) * -1) = D T x t y
    unfold D; ring

theorem key {T : ℝ} (hT : 1 < T) (x : ℝ) : f rho T x = 0 := by
  unfold f
  have h1 : ∫ t in (0:ℝ)..1, ∫ y, rho y t * K (T - t) (x - y)
      = ∫ t in (0:ℝ)..1, ∫ y, bb y * D T x t y := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact step1 (by linarith [ht.2]) x
  rw [h1, whole]
  · have hcont : Continuous (Function.uncurry fun t y => bb y * D T x t y) :=
      (bb_smooth.continuous.comp continuous_snd).mul (D_cont hT x)
    have hcs : HasCompactSupport (Function.uncurry fun t y => bb y * D T x t y) := by
      apply HasCompactSupport.intro ((isCompact_Icc (a := (1/4:ℝ)) (b := 3/4)).prod
        (isCompact_Icc (a := (-1/2:ℝ)) (b := 1/2)))
      intro p hp
      by_contra h
      apply hp
      have h' : bb p.2 * D T x p.1 p.2 ≠ 0 := h
      have hb := bb_supp _ (left_ne_zero_of_mul h')
      have hd := D_supp (right_ne_zero_of_mul h')
      rw [sub_zero, abs_le] at hb
      exact ⟨⟨hd.1, hd.2⟩, ⟨by linarith [hb.1], hb.2⟩⟩
    rw [integral_integral_swap_of_hasCompactSupport hcont hcs]
    have : ∀ y, ∫ t, bb y * D T x t y = 0 := by
      intro y
      rw [integral_const_mul, ftc hT, mul_zero]
    simp [this]
  · intro t ht
    by_contra h
    apply ht
    have : ∀ y, bb y * D T x t y = 0 := by
      intro y
      by_contra h2
      exact h (D_supp (right_ne_zero_of_mul h2))
    simp [this]

end W212H

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231818.main) := by
  rintro ⟨T, hT, H⟩
  have hadm : OMA.S_mo_231818.Admissible W212H.rho := by
    constructor
    · unfold W212H.rho
      exact ((W212H.bb_smooth.comp contDiff_fst).mul (W212H.cc1_smooth.comp contDiff_snd)).sub
        ((contDiff_const.mul (W212H.bb2_smooth.comp contDiff_fst)).mul
          (W212H.cc_smooth.comp contDiff_snd))
    · intro y t h
      unfold W212H.rho at h
      have hy : |y - 0| ≤ 1 / 2 ∧ |t - 1 / 2| ≤ 1 / 4 := by
        by_cases h1 : W212H.bb y * deriv W212H.cc t = 0
        · have h2 : deriv (deriv W212H.bb) y * W212H.cc t ≠ 0 := by
            intro h3; apply h; rw [h1, mul_assoc, h3]; ring
          exact ⟨W212H.bb2_supp _ (left_ne_zero_of_mul h2), W212H.cc_supp _ (right_ne_zero_of_mul h2)⟩
        · exact ⟨W212H.bb_supp _ (left_ne_zero_of_mul h1), W212H.cc1_supp _ (right_ne_zero_of_mul h1)⟩
      rw [sub_zero, abs_le] at hy
      rw [abs_le] at hy
      exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
  have hadm0 : OMA.S_mo_231818.Admissible (fun _ _ => 0) := by
    constructor
    · exact contDiff_const
    · intro y t h; exact absurd rfl h
  have heq := H W212H.rho (fun _ _ => 0) hadm hadm0 (fun x => by
    rw [W212H.key hT x]; unfold OMA.S_mo_231818.f; simp)
  obtain ⟨t0, ht0, hd⟩ := exists_deriv_eq_slope W212H.cc (by norm_num : (1/4:ℝ) < 1/2)
    W212H.cc_smooth.continuous.continuousOn
    ((W212H.cc_smooth.differentiable (by simp)).differentiableOn)
  rw [W212H.cc_half, W212H.cc_quarter] at hd
  have hb0 : W212H.bb 0 = 1 := W212H.bb_one.eq_of_nhds
  have hb1 : deriv W212H.bb =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [W212H.bb_one.eventually_nhds] with z hz
    have hz' : W212H.bb =ᶠ[𝓝 z] 1 := hz
    rw [hz'.deriv_eq]; simp
  have hb2 : deriv (deriv W212H.bb) 0 = 0 := by rw [hb1.deriv_eq]; simp
  have := congrFun (congrFun heq 0) t0
  unfold W212H.rho at this
  rw [hb0, hb2, hd] at this
  norm_num at this
