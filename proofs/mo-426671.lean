import OMAStatements.S_mo_426671

namespace CrescentGeometry

def domain : Set ℂ :=
  {z | ‖z - (1/2 : ℂ)‖ < 1/2 ∧ 1/4 < ‖z - (1/4 : ℂ)‖}

theorem isOpen_domain : IsOpen domain := by
  exact
    (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const).inter
      (isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm))

theorem bounded_domain : Bornology.IsBounded domain := by
  exact (Metric.isBounded_ball :
    Bornology.IsBounded (Metric.ball (1/2 : ℂ) (1/2))).subset
    (fun _ hz => by simpa only [Metric.mem_ball, dist_eq_norm] using hz.1)

private theorem norm_half : ‖(1/2 : ℂ)‖ = 1/2 := by
  rw [norm_div]
  norm_num [Complex.norm_two]

private theorem norm_three_halves : ‖(3/2 : ℂ)‖ = 3/2 := by
  rw [norm_div, Complex.norm_two,
    show ‖(3 : ℂ)‖ = 3 by simpa using Complex.norm_natCast 3]

theorem exteriorSphere :
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ frontier domain,
      ∃ c : ℂ, Metric.ball c r ⊆ domainᶜ ∧ dist q c = r := by
  refine ⟨1/4, by norm_num, ?_⟩
  intro q hq
  change q ∈ closure domain \ interior domain at hq
  rw [isOpen_domain.interior_eq] at hq
  have outerSubset : domain ⊆ {z | ‖z - (1/2 : ℂ)‖ ≤ 1/2} :=
    fun _ hz => le_of_lt hz.1
  have innerSubset : domain ⊆ {z | 1/4 ≤ ‖z - (1/4 : ℂ)‖} :=
    fun _ hz => le_of_lt hz.2
  have houter : ‖q - (1/2 : ℂ)‖ ≤ 1/2 :=
    (closure_minimal outerSubset
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)) hq.1
  have hinner : (1/4 : ℝ) ≤ ‖q - (1/4 : ℂ)‖ :=
    (closure_minimal innerSubset
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)) hq.1
  by_cases hb : ‖q - (1/2 : ℂ)‖ < 1/2
  · have heq : ‖q - (1/4 : ℂ)‖ = 1/4 := by
      exact le_antisymm (le_of_not_gt fun h => hq.2 ⟨hb, h⟩) hinner
    refine ⟨1/4, ?_, ?_⟩
    · intro z hz hzd
      exact (not_lt_of_ge (le_of_lt hzd.2)) (by
        simpa only [Metric.mem_ball, dist_eq_norm] using hz)
    · simpa only [dist_eq_norm] using heq
  · have heq : ‖q - (1/2 : ℂ)‖ = 1/2 := le_antisymm houter (le_of_not_gt hb)
    let c : ℂ := q + (1/2 : ℂ) * (q - 1/2)
    have hc₁ : dist q c = 1/4 := by
      rw [dist_eq_norm, show q - c = -((1/2 : ℂ) * (q - 1/2)) by dsimp [c]; ring,
        norm_neg, norm_mul, norm_half, heq]
      norm_num
    have hc₂ : dist c (1/2 : ℂ) = 3/4 := by
      rw [dist_eq_norm, show c - (1/2 : ℂ) = (3/2 : ℂ) * (q - 1/2) by dsimp [c]; ring,
        norm_mul, norm_three_halves, heq]
      norm_num
    refine ⟨c, ?_, hc₁⟩
    intro z hz hzd
    have ht := dist_triangle c z (1/2 : ℂ)
    rw [hc₂, dist_comm c z, dist_eq_norm z (1/2 : ℂ)] at ht
    have hzb : dist z c < 1/4 := Metric.mem_ball.mp hz
    exact (not_lt_of_ge (show (1/2 : ℝ) ≤ ‖z - (1/2 : ℂ)‖ by linarith)) hzd.1

private theorem normSq_half_sub (z : ℂ) :
    ‖z - (1/2 : ℂ)‖ ^ 2 = Complex.normSq z - z.re + 1/4 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  <;> ring

private theorem normSq_quarter_sub (z : ℂ) :
    ‖z - (1/4 : ℂ)‖ ^ 2 = Complex.normSq z - z.re / 2 + 1/16 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  <;> ring

theorem mem_domain_iff (z : ℂ) :
    z ∈ domain ↔ z ≠ 0 ∧ 1 < (z⁻¹).re ∧ (z⁻¹).re < 2 := by
  have hs₁ := sq_lt_sq₀ (norm_nonneg (z - (1/2 : ℂ))) (by norm_num : (0:ℝ) ≤ 1/2)
  have hs₂ := sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1/4) (norm_nonneg (z - (1/4 : ℂ)))
  change (‖z - (1/2 : ℂ)‖ < 1/2 ∧ 1/4 < ‖z - (1/4 : ℂ)‖) ↔ _
  rw [← hs₁, ← hs₂, normSq_half_sub, normSq_quarter_sub]
  by_cases hz : z = 0
  · subst z
    simp [Complex.normSq_zero]
    <;> norm_num
  · have hp : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
    rw [Complex.inv_re, lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨hz, by linarith, by linarith⟩
    · rintro ⟨_, h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩

theorem isConnected_domain : IsConnected domain := by
  let S : Set ℂ := {z | 1 < z.re ∧ z.re < 2}
  have hconv : Convex ℝ S :=
    (convex_Ioo (𝕜 := ℝ) (1 : ℝ) (2 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hnonempty : S.Nonempty := by
    refine ⟨3/2, ?_⟩
    change 1 < (3/2 : ℂ).re ∧ (3/2 : ℂ).re < 2
    norm_num [Complex.div_re, Complex.normSq_apply]
  have hnz : ∀ z ∈ S, z ≠ 0 := by
    rintro z hz rfl
    change 1 < (0 : ℂ).re ∧ (0 : ℂ).re < 2 at hz
    norm_num at hz
  have heq : (fun z : ℂ => z⁻¹) '' S = domain := by
    ext z
    rw [mem_domain_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change 1 < w.re ∧ w.re < 2 at hw
      exact ⟨inv_ne_zero (hnz w hw), by simpa only [inv_inv] using hw⟩
    · rintro ⟨_, h₁, h₂⟩
      exact ⟨z⁻¹, ⟨h₁, h₂⟩, inv_inv z⟩
  rw [← heq]
  exact (hconv.isConnected hnonempty).image _ fun _ hz =>
    (continuousAt_inv₀ (hnz _ hz)).continuousWithinAt

end CrescentGeometry

open Set Complex

namespace CrescentMaps

noncomputable section

def strip : Set ℂ := {w | 1 < w.re ∧ w.re < 2}
def halfPlane : Set ℂ := {v | 0 < v.im}
def disk : Set ℂ := Metric.ball 0 1

def rotate (w : ℂ) : ℂ := (Real.pi : ℂ) * I * (w - 1)
def expStrip (w : ℂ) : ℂ := exp (rotate w)
def cayley (v : ℂ) : ℂ := (v - I) / (v + I)
def f (z : ℂ) : ℂ := cayley (expStrip z⁻¹)

private theorem rotate_im (w : ℂ) : (rotate w).im = Real.pi * (w.re - 1) := by
  simp [rotate, Complex.mul_im, Complex.mul_re, Complex.sub_re]

private theorem angleRange {w : ℂ} (hw : w ∈ strip) :
    0 < (rotate w).im ∧ (rotate w).im < Real.pi := by
  change 1 < w.re ∧ w.re < 2 at hw
  rw [rotate_im]
  constructor
  · exact mul_pos Real.pi_pos (sub_pos.mpr hw.1)
  · nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hw.2)]

private theorem mulI_pi_ne_zero : (Real.pi : ℂ) * I ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') Complex.I_ne_zero

private theorem expStrip_maps : MapsTo expStrip strip halfPlane := by
  intro w hw
  change 0 < (exp (rotate w)).im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (angleRange hw).1 (angleRange hw).2)

private theorem expStrip_inj : InjOn expStrip strip := by
  intro w hw v hv h
  have log_left (u : ℂ) (hu : u ∈ strip) : log (expStrip u) = rotate u :=
    Complex.log_exp (lt_trans (by linarith [Real.pi_pos]) (angleRange hu).1) (angleRange hu).2.le
  have hm : rotate w = rotate v := by rw [← log_left w hw, ← log_left v hv, h]
  have hh := mul_left_cancel₀ mulI_pi_ne_zero hm
  exact sub_left_injective hh

private theorem expStrip_surj : SurjOn expStrip strip halfPlane := by
  intro v hv
  change 0 < v.im at hv
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have log_lo : 0 < (log v).im := by
    rw [Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hv.le)
      (by intro h; exact hv.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  have log_hi : (log v).im < Real.pi := by
    rw [Complex.log_im]
    exact Complex.arg_lt_pi_iff.mpr (Or.inr hv.ne')
  let w : ℂ := 1 + log v / ((Real.pi : ℂ) * I)
  have he : rotate w = log v := by
    unfold rotate w
    field_simp [mulI_pi_ne_zero]
    <;> ring
  have hθ := congrArg Complex.im he
  rw [rotate_im] at hθ
  have hw : w ∈ strip := by
    change 1 < w.re ∧ w.re < 2
    constructor
    · have ht : 0 < Real.pi * (w.re - 1) := hθ ▸ log_lo
      exact sub_pos.mp (pos_of_mul_pos_right ht Real.pi_pos.le)
    · have hu : Real.pi * (w.re - 1) < Real.pi * 1 := by simpa [hθ] using log_hi
      linarith [lt_of_mul_lt_mul_left hu Real.pi_pos.le]
  refine ⟨w, hw, ?_⟩
  rw [expStrip, he, Complex.exp_log hv0]

private theorem cayley_den_ne {v : ℂ} (hv : v ∈ halfPlane) : v + I ≠ 0 := by
  change 0 < v.im at hv
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  linarith

private theorem cayley_disk_iff {v : ℂ} (h : v + I ≠ 0) :
    cayley v ∈ disk ↔ v ∈ halfPlane := by
  change dist (cayley v) 0 < 1 ↔ 0 < v.im
  rw [dist_zero_right, cayley, norm_div, div_lt_one (norm_pos_iff.mpr h)]
  have h₁ : ‖v - I‖ ^ 2 = v.re ^ 2 + (v.im - 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, pow_two]
  have h₂ : ‖v + I‖ ^ 2 = v.re ^ 2 + (v.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, pow_two]
  constructor
  · intro hv
    have hsq := pow_lt_pow_left₀ hv (norm_nonneg _) (by decide : 2 ≠ 0)
    nlinarith only [h₁, h₂, hsq]
  · intro hv
    by_contra! hh
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖v + I‖) hh 2
    nlinarith only [h₁, h₂, hsq, hv]

private theorem cayley_bij : BijOn cayley halfPlane disk := by
  refine ⟨fun v hv => (cayley_disk_iff (cayley_den_ne hv)).mpr hv, ?_, ?_⟩
  · intro v hv w hw h
    unfold cayley at h
    have hcross := (div_eq_div_iff (cayley_den_ne hv) (cayley_den_ne hw)).mp h
    have hh : (v - w) * (2 * I) = 0 := by linear_combination hcross
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by simp [I_ne_zero]))
  · intro w hw
    have hw_ne : 1 - w ≠ 0 := by
      intro he
      have he' : w = 1 := (sub_eq_zero.mp he).symm
      simp [disk, he'] at hw
    let v : ℂ := I * (1 + w) / (1 - w)
    have hden_eq : v + I = 2 * I / (1 - w) := by
      dsimp [v]
      field_simp
      <;> ring
    have hden : v + I ≠ 0 := by
      rw [hden_eq]
      exact div_ne_zero (by simp [I_ne_zero]) hw_ne
    have hval : cayley v = w := by
      rw [cayley, div_eq_iff hden]
      dsimp [v]
      field_simp
      <;> ring
    exact ⟨v, (cayley_disk_iff hden).mp (hval ▸ hw), hval⟩

theorem bij_f_of_inv {domain : Set ℂ}
    (hd : ∀ z, z ∈ domain ↔ z ≠ 0 ∧ z⁻¹ ∈ strip) : BijOn f domain disk := by
  have invBij : BijOn (fun z : ℂ => z⁻¹) domain strip := by
    refine ⟨fun z hz => ((hd z).mp hz).2, ?_, ?_⟩
    · intro x _ y _ h
      simpa only [inv_inv] using congrArg Inv.inv h
    · intro w hw
      have hne : w ≠ 0 := by
        change 1 < w.re ∧ w.re < 2 at hw
        intro h
        norm_num [h] at hw
      exact ⟨w⁻¹, (hd _).mpr ⟨inv_ne_zero hne, by simpa only [inv_inv] using hw⟩, inv_inv w⟩
  have e : BijOn expStrip strip halfPlane := ⟨expStrip_maps, expStrip_inj, expStrip_surj⟩
  exact cayley_bij.comp (e.comp invBij)

theorem differentiableOn_f_of_inv {domain : Set ℂ}
    (hd : ∀ z, z ∈ domain ↔ z ≠ 0 ∧ z⁻¹ ∈ strip) : DifferentiableOn ℂ f domain := by
  intro z hz
  obtain ⟨hz0, hzs⟩ := (hd z).mp hz
  have h₁ : DifferentiableAt ℂ (fun u : ℂ => expStrip u⁻¹) z := by
    unfold expStrip rotate
    fun_prop
  exact ((h₁.sub_const I).div (h₁.add_const I) (cayley_den_ne (expStrip_maps hzs))).differentiableWithinAt

end

end CrescentMaps

namespace CrescentLimits

open Filter Set
open scoped Topology

noncomputable section

open CrescentMaps

def midline (t : ℝ) : ℂ := (3/2 : ℂ) + (t : ℂ) * Complex.I

def approach (t : ℝ) : ℂ := (midline t)⁻¹

lemma midline_re (t : ℝ) : (midline t).re = 3/2 := by
  norm_num [midline, Complex.div_re, Complex.mul_re, Complex.add_re]

lemma midline_im (t : ℝ) : (midline t).im = t := by
  norm_num [midline, Complex.div_im, Complex.mul_im, Complex.add_im]

lemma midline_ne_zero (t : ℝ) : midline t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [midline_re, Complex.zero_re] at h'
  norm_num at h'

lemma midline_mem (t : ℝ) : midline t ∈ strip := by
  change 1 < (midline t).re ∧ (midline t).re < 2
  rw [midline_re]
  norm_num

lemma approach_tendsto (σ : ℝ) (hσ : |σ| = 1) :
    Tendsto (fun n : ℕ => approach (σ * n)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnorm : Tendsto (fun n : ℕ => ‖midline (σ * n)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n : ℕ => ?_) hn
    calc
      (n : ℝ) = |(midline (σ * n)).im| := by
        rw [midline_im, abs_mul, hσ, one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ ‖midline (σ * n)‖ := Complex.abs_im_le_norm _
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [approach, norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hnorm

private lemma expStrip_midline (t : ℝ) :
    expStrip (midline t) = Complex.I * (Real.exp (-(Real.pi * t)) : ℂ) := by
  have h :
      rotate (midline t) = (Real.pi : ℂ) / 2 * Complex.I + (-(Real.pi * t) : ℝ) := by
    push_cast
    unfold rotate midline
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> ring
  unfold expStrip
  rw [h, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp]

private lemma cayley_mul_I (a : ℂ) (ha : a + 1 ≠ 0) :
    cayley (Complex.I * a) = (a - 1) / (a + 1) := by
  have h₁ : Complex.I * a - Complex.I = Complex.I * (a - 1) := by ring
  have h₂ : Complex.I * a + Complex.I = Complex.I * (a + 1) := by ring
  unfold cayley
  rw [h₁, h₂]
  field_simp [Complex.I_ne_zero, ha] <;> ring

private lemma cayley_inv_mul_I (a : ℂ) (h₀ : a ≠ 0) (ha : a + 1 ≠ 0) :
    cayley (Complex.I * a⁻¹) = (1 - a) / (1 + a) := by
  have hsum : 1 + a ≠ 0 := by simpa [add_comm] using ha
  have hi : a⁻¹ + 1 ≠ 0 := by
    intro h
    have hz : a * (a⁻¹ + 1) = 0 := by rw [h, mul_zero]
    rw [mul_add, mul_inv_cancel₀ h₀, mul_one] at hz
    exact hsum hz
  rw [cayley_mul_I _ hi]
  field_simp [h₀, ha, hi, hsum]
  <;> ring

private def scalar (t : ℝ) : ℂ := (Real.exp (-(Real.pi * t)) : ℂ)

private lemma scalar_nonzero (t : ℝ) : scalar t ≠ 0 := by
  unfold scalar
  exact_mod_cast (Real.exp_ne_zero (-(Real.pi * t)))

private lemma scalar_add_one_nonzero (t : ℝ) : scalar t + 1 ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  have hpositive := Real.exp_pos (-(Real.pi * t))
  change Real.exp (-(Real.pi * t)) + 1 = 0 at h'
  linarith

private lemma scalar_tendsto :
    Tendsto (fun n : ℕ => scalar n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hscale := hn.const_mul_atTop Real.pi_pos
  have hr := Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  simpa [scalar, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hr

lemma f_approach_pos_tendsto :
    Tendsto (fun n : ℕ => f (approach n)) atTop (𝓝 (-1)) := by
  have hconst : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have hc : Tendsto (fun n : ℕ => (scalar n - 1) / (scalar n + 1)) atTop (𝓝 (-1 : ℂ)) := by
    have h := (scalar_tendsto.sub hconst).div
      (scalar_tendsto.add hconst) (by norm_num : (0 : ℂ) + 1 ≠ 0)
    change Tendsto (fun n : ℕ => (scalar n - 1) / (scalar n + 1)) atTop
      (𝓝 ((0 - 1) / (0 + 1) : ℂ)) at h
    simpa using h
  refine hc.congr fun n => ?_
  rw [f, approach, inv_inv, expStrip_midline]
  exact (cayley_mul_I _ (scalar_add_one_nonzero n)).symm

lemma f_approach_neg_tendsto :
    Tendsto (fun n : ℕ => f (approach (-(n : ℝ)))) atTop (𝓝 1) := by
  have hconst : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have hc : Tendsto (fun n : ℕ => (1 - scalar n) / (1 + scalar n)) atTop (𝓝 (1 : ℂ)) := by
    have h := (hconst.sub scalar_tendsto).div
      (hconst.add scalar_tendsto) (by norm_num : (1 : ℂ) + 0 ≠ 0)
    change Tendsto (fun n : ℕ => (1 - scalar n) / (1 + scalar n)) atTop
      (𝓝 ((1 - 0) / (1 + 0) : ℂ)) at h
    simpa using h
  refine hc.congr fun n => ?_
  rw [f, approach, inv_inv, expStrip_midline]
  have he : (Real.exp (-(Real.pi * -(n : ℝ))) : ℂ) = (scalar n)⁻¹ := by
    rw [scalar, ← Complex.ofReal_inv, ← Real.exp_neg]
    ring_nf
  rw [he]
  exact (cayley_inv_mul_I _ (scalar_nonzero n) (scalar_add_one_nonzero n)).symm

theorem no_continuous_extension {s : Set ℂ} (hs : ∀ t : ℝ, approach t ∈ s)
    (g : ℂ → ℂ) (hAgrees : EqOn g f s) (hg : ContinuousOn g (closure s)) : False := by
  have hpos : Tendsto (fun n : ℕ => approach n) atTop (𝓝 (0 : ℂ)) := by
    simpa using approach_tendsto 1 (by norm_num)
  have hneg : Tendsto (fun n : ℕ => approach (-(n : ℝ))) atTop (𝓝 (0 : ℂ)) := by
    simpa using approach_tendsto (-1) (by norm_num)
  have hz : (0 : ℂ) ∈ closure s :=
    mem_closure_of_tendsto hpos (Eventually.of_forall fun n => hs n)
  have hc : Tendsto g (𝓝[closure s] 0) (𝓝 (g 0)) := hg 0 hz
  have hpw : Tendsto (fun n : ℕ => approach n) atTop (𝓝[closure s] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpos, Eventually.of_forall fun n => subset_closure (hs n)⟩
  have hmw : Tendsto (fun n : ℕ => approach (-(n : ℝ))) atTop (𝓝[closure s] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hneg, Eventually.of_forall fun n => subset_closure (hs (-(n : ℝ)))⟩
  have hp := hc.comp hpw
  have hm := hc.comp hmw
  have hfp : Tendsto (fun n : ℕ => f (approach n)) atTop (𝓝 (g 0)) :=
    hp.congr fun n => hAgrees (hs n)
  have hfm : Tendsto (fun n : ℕ => f (approach (-(n : ℝ)))) atTop (𝓝 (g 0)) :=
    hm.congr fun n => hAgrees (hs (-(n : ℝ)))
  have hp' := tendsto_nhds_unique hfp f_approach_pos_tendsto
  have hm' := tendsto_nhds_unique hfm f_approach_neg_tendsto
  have hcontra : (-1 : ℂ) = 1 := hp'.symm.trans hm'
  norm_num at hcontra

end

end CrescentLimits

namespace OMA.S_mo_426671

noncomputable section

private theorem inv_strip (z : ℂ) :
    z ∈ CrescentGeometry.domain ↔ z ≠ 0 ∧ z⁻¹ ∈ CrescentMaps.strip :=
  CrescentGeometry.mem_domain_iff z

private theorem approach_mem (t : ℝ) : CrescentLimits.approach t ∈ CrescentGeometry.domain := by
  apply (inv_strip _).mpr
  exact ⟨inv_ne_zero (CrescentLimits.midline_ne_zero t),
    by simpa only [CrescentLimits.approach, inv_inv] using CrescentLimits.midline_mem t⟩

private theorem existence :
    ∃ (Ω : Set ℂ) (f : ℂ → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ UniformExteriorSphere Ω ∧
      ConformalMapOntoDisk Ω f ∧
      ¬ ∃ F : ℂ → ℂ, ContinuousOn F (closure Ω) ∧ Set.EqOn F f Ω := by
  refine ⟨CrescentGeometry.domain, CrescentMaps.f, CrescentGeometry.isOpen_domain,
    CrescentGeometry.isConnected_domain, CrescentGeometry.bounded_domain,
    CrescentGeometry.exteriorSphere, ⟨CrescentMaps.differentiableOn_f_of_inv inv_strip,
      CrescentMaps.bij_f_of_inv inv_strip⟩, ?_⟩
  rintro ⟨F, hcontinuous, hequals⟩
  exact CrescentLimits.no_continuous_extension approach_mem F hequals hcontinuous

end

end OMA.S_mo_426671

theorem OMA.solution : type_of% @OMA.S_mo_426671.main := by
  exact OMA.S_mo_426671.existence
