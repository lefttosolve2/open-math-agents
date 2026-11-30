import OMAStatements.S_mo_497372

open Set MeasureTheory Filter
open scoped ContDiff BigOperators Pointwise Topology
open OMA.S_mo_497372

namespace ThinShell

abbrev Plane := Vec 2
abbrev Euclid := EuclideanSpace ℝ (Fin 2)

def q (z : Plane) : ℝ := ∑ i, (z i)^2

def band (a b : ℝ) : Set Plane := q ⁻¹' Ioo a b

noncomputable def peak (z : Plane) : ℝ := 1 - expNegInvGlue (q z)

theorem q_nonneg (z : Plane) : 0 ≤ q z :=
  Finset.sum_nonneg fun i _ => sq_nonneg (z i)

theorem q_pos {z : Plane} (hz : z ≠ 0) : 0 < q z := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f := fun i => (z i)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem q_smul (t : ℝ) (z : Plane) : q (t • z) = t^2 * q z := by
  simp [q, mul_pow, mul_add]

theorem q_neg (z : Plane) : q (-z) = q z := by
  simp [q]

theorem q_smooth : ContDiff ℝ ∞ q := by
  unfold q
  fun_prop

theorem peak_smooth : ContDiff ℝ ∞ peak :=
  contDiff_const.sub (expNegInvGlue.contDiff.comp q_smooth)

theorem peak_zero : peak 0 = 1 := by simp [peak, q]

theorem peak_range {z : Plane} (hz : z ≠ 0) : 0 < peak z ∧ peak z < 1 := by
  have hq := q_pos hz
  have hglue : expNegInvGlue (q z) < 1 := by
    rw [expNegInvGlue, if_neg hq.not_ge, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos (inv_pos.mpr hq))
  exact ⟨sub_pos.mpr hglue, sub_lt_self _ (expNegInvGlue.pos_of_pos hq)⟩

theorem glue_strict : StrictMonoOn expNegInvGlue (Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  have hy : 0 < y := hx.trans_lt hxy
  rcases hx.eq_or_lt with h | h
  · rw [← h, expNegInvGlue.zero]
    exact expNegInvGlue.pos_of_pos hy
  · rw [expNegInvGlue, if_neg h.not_ge, expNegInvGlue, if_neg hy.not_ge]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_lt_inv₀ hy h |>.mpr hxy))

theorem glue_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    expNegInvGlue x < expNegInvGlue y ↔ x < y :=
  glue_strict.lt_iff_lt hx hy

theorem shell_eq_band {τ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b < 1)
    (hga : expNegInvGlue a = (1 - τ) / 2) (hgb : expNegInvGlue b = 1 - τ) :
    shell peak τ = band a b := by
  ext z
  have hd : z ∈ disk 2 ↔ q z < 1 := Iff.rfl
  have h₁ := glue_lt (q_nonneg z) hb
  have h₂ := glue_lt ha (q_nonneg z)
  rw [hga] at h₂
  rw [hgb] at h₁
  change (z ∈ disk 2 ∧ τ < 1 - expNegInvGlue (q z) ∧
    1 - expNegInvGlue (q z) < (τ + 1) / 2) ↔ a < q z ∧ q z < b
  rw [hd]
  constructor
  · rintro ⟨_, h, h'⟩
    exact ⟨h₂.mp (by linarith), h₁.mp (by linarith)⟩
  · rintro ⟨h, h'⟩
    refine ⟨h'.trans hb1, ?_, ?_⟩
    · have := h₁.mpr h'
      linarith
    · have := h₂.mpr h
      linarith

theorem glue_one_lower : (1 / 10 : ℝ) < expNegInvGlue 1 := by
  rw [expNegInvGlue, if_neg (by norm_num), inv_one, Real.exp_neg]
  rw [← one_div]
  exact (lt_div_iff₀ (Real.exp_pos 1)).2 (by linarith [Real.exp_one_lt_three])

theorem glue_exists {v : ℝ} (hv : 0 < v) (hv' : v < expNegInvGlue 1) :
    ∃ a ∈ Ioo (0 : ℝ) 1, expNegInvGlue a = v := by
  have h := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (expNegInvGlue.contDiff (n := 0)).continuous.continuousOn
  obtain ⟨a, ha, heq⟩ := h (show v ∈ Icc (expNegInvGlue 0) (expNegInvGlue 1) by
    simpa using And.intro hv.le hv'.le)
  have h₀ : a ≠ 0 := by
    intro e
    rw [e, expNegInvGlue.zero] at heq
    exact hv.ne heq
  have h₁ : a ≠ 1 := by
    intro e
    rw [e] at heq
    exact hv'.ne heq.symm
  exact ⟨a, ⟨lt_of_le_of_ne ha.1 h₀.symm, lt_of_le_of_ne ha.2 h₁⟩, heq⟩

theorem band_of_shell {τ : ℝ} (hτ : τ ∈ Ioo (9 / 10 : ℝ) 1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ shell peak τ = band a b := by
  obtain ⟨a, ha, hga⟩ := glue_exists (v := (1 - τ)/2) (by linarith [hτ.2])
    (lt_trans (by linarith [hτ.1]) glue_one_lower)
  obtain ⟨b, hb, hgb⟩ := glue_exists (v := 1 - τ) (by linarith [hτ.2])
    (lt_trans (by linarith [hτ.1]) glue_one_lower)
  have hab : a < b := (glue_lt ha.1.le hb.1.le).1 (by rw [hga, hgb]; linarith [hτ.2])
  exact ⟨a, b, ha.1, hab, hb.2, shell_eq_band ha.1.le hb.1.le hb.2 hga hgb⟩

noncomputable def toPlane : Euclid ≃L[ℝ] Plane :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)

theorem q_toPlane (z : Euclid) : q (toPlane z) = ‖z‖^2 :=
  (EuclideanSpace.real_norm_sq_eq z).symm

theorem band_open (a b : ℝ) : IsOpen (band a b) :=
  isOpen_Ioo.preimage q_smooth.continuous

theorem band_connected {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsConnected (band a b) := by
  have hrank : 1 < Module.rank ℝ Euclid := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hs := isConnected_sphere hrank (0 : Euclid) (r := 1) (by norm_num)
  let F : ℝ × Euclid → Plane := fun p => p.1 • toPlane p.2
  have hc : Continuous F := continuous_fst.smul (toPlane.continuous.comp continuous_snd)
  have hi : IsConnected (Ioo (Real.sqrt a) (Real.sqrt b)) :=
    isConnected_Ioo (Real.sqrt_lt_sqrt ha hab)
  have heq : F '' (Ioo (Real.sqrt a) (Real.sqrt b) ×ˢ Metric.sphere (0 : Euclid) 1) =
      band a b := by
    ext z
    constructor
    · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
      have hn : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
      change a < q (r • toPlane y) ∧ q (r • toPlane y) < b
      rw [q_smul, q_toPlane, hn, one_pow, mul_one]
      have h₁ := Real.sq_sqrt ha
      have h₂ := Real.sq_sqrt (ha.trans hab.le)
      have hr0 := (Real.sqrt_nonneg a).trans_lt hr.1
      exact ⟨by nlinarith [hr.1, mul_pos (sub_pos.mpr hr.1) (show 0 < r + Real.sqrt a by positivity)],
        by nlinarith [hr.2, mul_pos (sub_pos.mpr hr.2) (show 0 < Real.sqrt b + r by positivity)]⟩
    · intro hz
      let y := toPlane.symm z
      have hq : q z = ‖y‖^2 := by simpa [y] using q_toPlane y
      change a < q z ∧ q z < b at hz
      have hy0 : 0 < ‖y‖ := by
        by_contra! h
        have h' : ‖y‖ = 0 := le_antisymm h (norm_nonneg _)
        rw [hq, h', zero_pow (by decide)] at hz
        exact (not_lt_of_ge ha) hz.1
      refine ⟨(‖y‖, ‖y‖⁻¹ • y), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · have h := Real.sqrt_lt_sqrt ha hz.1
        simpa [hq, Real.sqrt_sq (norm_nonneg y)] using h
      · have h := Real.sqrt_lt_sqrt (q_nonneg z) hz.2
        simpa [hq, Real.sqrt_sq (norm_nonneg y)] using h
      · simp [norm_smul, inv_mul_cancel₀ hy0.ne']
      · simp [F, smul_smul, mul_inv_cancel₀ hy0.ne', y]
  rw [← heq]
  exact (hi.prod hs).image F hc.continuousOn

theorem closure_band_bounds {a b : ℝ} {z : Plane} (hz : z ∈ closure (band a b)) :
    a ≤ q z ∧ q z ≤ b := by
  have hsub : band a b ⊆ q ⁻¹' Icc a b := fun _ h => ⟨h.1.le, h.2.le⟩
  exact closure_minimal hsub (isClosed_Icc.preimage q_smooth.continuous) hz

theorem peak_noncritical {z : Plane} (hz : 0 < q z) : fderiv ℝ peak z ≠ 0 := by
  have hglue : HasDerivAt expNegInvGlue
      ((q z)⁻¹ ^ 2 * Real.exp (-(q z)⁻¹)) (q z) := by
    have heq : expNegInvGlue =ᶠ[𝓝 (q z)] fun x => Real.exp (-x⁻¹) := by
      filter_upwards [lt_mem_nhds hz] with x hx
      simp [expNegInvGlue, hx.not_ge]
    simpa only [Pi.neg_apply, neg_neg, inv_pow, mul_comm] using
      ((hasDerivAt_inv hz.ne').neg.exp).congr_of_eventuallyEq heq
  have hq : HasDerivAt (fun t : ℝ => q (t • z)) (2 * q z) 1 := by
    simp only [q_smul]
    simpa using ((hasDerivAt_id' (x := (1 : ℝ))).pow 2).mul_const (q z)
  have hglue' : HasDerivAt expNegInvGlue
      ((q z)⁻¹ ^ 2 * Real.exp (-(q z)⁻¹)) (q ((1 : ℝ) • z)) := by
    simpa only [one_smul] using hglue
  have h₁ : HasDerivAt (fun t : ℝ => peak (t • z))
      (-((q z)⁻¹ ^ 2 * Real.exp (-(q z)⁻¹) * (2 * q z))) 1 := by
    simpa only [peak, Function.comp_def, zero_sub] using
      (hglue'.comp 1 hq).const_sub (1 : ℝ)
  intro he
  have hf := (peak_smooth.differentiable (by norm_num)).differentiableAt (x := z)
  have h₂ : HasDerivAt (fun t : ℝ => peak (t • z)) 0 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).smul_const z
    have hf' : HasFDerivAt peak (0 : Plane →L[ℝ] ℝ) ((1 : ℝ) • z) := by simpa [he] using hf.hasFDerivAt
    simpa [Function.comp_def] using hf'.comp_hasDerivAt 1 h
  have hp : 0 < (q z)⁻¹ ^ 2 * Real.exp (-(q z)⁻¹) * (2 * q z) := by positivity
  exact (neg_ne_zero.mpr hp.ne') (h₁.unique h₂)

theorem shell_geom {τ : ℝ} (hτ : τ ∈ Ioo (9 / 10 : ℝ) 1) :
    IsConnected (shell peak τ) ∧ closure (shell peak τ) ⊆ disk 2 ∧
      ∀ z ∈ frontier (shell peak τ), fderiv ℝ peak z ≠ 0 := by
  obtain ⟨a, b, ha, hab, hb, heq⟩ := band_of_shell hτ
  rw [heq]
  refine ⟨band_connected ha.le hab, ?_, ?_⟩
  · intro z hz
    exact (closure_band_bounds hz).2.trans_lt hb
  · intro z hz
    exact peak_noncritical (ha.trans_le (closure_band_bounds hz.1).1)

end ThinShell

namespace ThinShell

def sublevel (b : ℝ) : Set Plane := {z | q z < b}

theorem sublevel_open (b : ℝ) : IsOpen (sublevel b) :=
  isOpen_Iio.preimage q_smooth.continuous

theorem sublevel_bounded {b : ℝ} :
    sublevel b ⊆ Metric.closedBall (0 : Plane) (Real.sqrt b) := by
  intro z hz
  change q z < b at hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg b)]
  intro i
  rw [Real.norm_eq_abs]
  have h : (z i)^2 ≤ q z :=
    Finset.single_le_sum (f := fun j => (z j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h' := Real.sqrt_le_sqrt (h.trans hz.le)
  rwa [Real.sqrt_sq_eq_abs] at h'

theorem sublevel_finite (b : ℝ) : volume (sublevel b) ≠ ⊤ :=
  measure_ne_top_of_subset (sublevel_bounded (b := b))
    (isCompact_closedBall (0 : Plane) (Real.sqrt b)).measure_ne_top

theorem sublevel_scale {b : ℝ} (hb : 0 < b) :
    sublevel b = Real.sqrt b • sublevel 1 := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hs₂ := Real.sq_sqrt hb.le
  ext z
  constructor
  · intro hz
    change q z < b at hz
    refine ⟨(Real.sqrt b)⁻¹ • z, ?_, smul_inv_smul₀ hs.ne' z⟩
    change q ((Real.sqrt b)⁻¹ • z) < 1
    rw [q_smul, inv_pow, hs₂, ← div_eq_inv_mul]
    exact (div_lt_one hb).2 hz
  · rintro ⟨y, hy, rfl⟩
    change q (Real.sqrt b • y) < b
    change q y < 1 at hy
    rw [q_smul, hs₂]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hy hb

theorem sublevel_volume {b : ℝ} (hb : 0 < b) :
    volume.real (sublevel b) = b * volume.real (sublevel 1) := by
  have hm : volume (sublevel b) =
      ENNReal.ofReal b * volume (sublevel 1) := by
    rw [sublevel_scale hb, Measure.addHaar_smul_of_nonneg volume (Real.sqrt_nonneg b)]
    rw [show Module.finrank ℝ Plane = 2 by simp, Real.sq_sqrt hb.le]
  simp [Measure.real, hm, ENNReal.toReal_mul, hb.le]

theorem band_vol_le {a b : ℝ} (ha : 0 < a) (hab : a < b) {A : Set Plane}
    (hA : A ⊆ band a b) :
    volume.real A ≤ (b - a) * volume.real (sublevel 1) := by
  have ha' : sublevel a ⊆ sublevel b := fun _ hz => lt_trans hz hab
  have hsub : A ⊆ sublevel b \ sublevel a := by
    intro z hz
    have h := hA hz
    exact ⟨h.2, fun h' => (not_lt_of_ge h.1.le) h'⟩
  have hfin := sublevel_finite b
  calc
    _ ≤ volume.real (sublevel b \ sublevel a) :=
      measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hfin)
    _ = _ := by
      rw [measureReal_sdiff ha' (sublevel_open a).measurableSet hfin,
        sublevel_volume (ha.trans hab), sublevel_volume ha]
      ring

theorem integral_coord_zero {a b : ℝ} (i : Fin 2) :
    (∫ z in band a b, z i) = 0 := by
  classical
  let A := band a b
  let u : Plane → ℝ := fun z => z i
  have hneg : ∀ z : Plane, -z ∈ A ↔ z ∈ A := by
    intro z
    change q (-z) ∈ Ioo a b ↔ q z ∈ Ioo a b
    rw [q_neg]
  have hf : (fun z : Plane => A.indicator u (-z)) =
      (fun z : Plane => -A.indicator u z) := by
    funext z
    by_cases hz : z ∈ A
    · simp [hz, (hneg z).2 hz, u]
    · simp [hz, mt (hneg z).1 hz]
  have h := integral_neg_eq_self (A.indicator u) (volume : Measure Plane)
  rw [hf, integral_neg, integral_indicator (band_open a b).measurableSet] at h
  change -(∫ z in band a b, z i) = ∫ z in band a b, z i at h
  linarith

theorem coord_energy (i : Fin 2) : energy (fun z : Plane => z i) = fun _ => 1 := by
  classical
  funext z
  let L : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change (∑ j : Fin 2, (fderiv ℝ L z (Pi.single j 1))^2) = 1
  rw [L.fderiv]
  simp only [L, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji.symm]
  · simp

theorem continuous_integrableOn {f : Plane → ℝ} (hf : Continuous f) {A : Set Plane}
    (hA : A ⊆ sublevel 1) : IntegrableOn f A :=
  (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Plane) (Real.sqrt 1))).mono_set
      (hA.trans (sublevel_bounded (b := 1)))

theorem thin_level {k : ℝ} (hk : 10 < k) :
    1 - Real.exp (-k) ∈ Ioo (9 / 10 : ℝ) 1 := by
  have hk0 : 0 < k := by linarith
  have hb : (10 : ℝ) < Real.exp k := by
    linarith [Real.add_one_lt_exp hk0.ne']
  have he : Real.exp (-k) < 1 / 10 := by
    rw [Real.exp_neg, ← one_div]
    exact (div_lt_iff₀ (Real.exp_pos k)).2 (by linarith)
  exact ⟨by linarith, by linarith [Real.exp_pos (-k)]⟩

theorem thin_shell {k : ℝ} (hk : 0 < k) :
    shell peak (1 - Real.exp (-k)) ⊆ band (k + 1)⁻¹ k⁻¹ := by
  have hk' : 0 < k + 1 := by positivity
  have hf (t : ℝ) (ht : 0 < t) : expNegInvGlue t⁻¹ = Real.exp (-t) := by
    simp [expNegInvGlue, (inv_pos.mpr ht).not_ge]
  have hh : Real.exp (-(k + 1)) < Real.exp (-k) / 2 := by
    rw [neg_add, Real.exp_add, Real.exp_neg 1, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left
      ((inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).2 Real.exp_one_gt_two)
      (Real.exp_pos _)
  intro z hz
  change z ∈ disk 2 ∧ 1 - Real.exp (-k) < 1 - expNegInvGlue (q z) ∧
    1 - expNegInvGlue (q z) < (1 - Real.exp (-k) + 1) / 2 at hz
  constructor
  · apply (glue_lt (inv_nonneg.mpr hk'.le) (q_nonneg z)).1
    rw [hf _ hk']
    exact hh.trans (by linarith [hz.2.2])
  · apply (glue_lt (q_nonneg z) (inv_nonneg.mpr hk.le)).1
    rw [hf _ hk]
    linarith [hz.2.1]

end ThinShell

open ThinShell

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497372.main) := by
  intro h
  obtain ⟨C, hC, hP⟩ := h 2 (by decide) peak peak_zero
    peak_smooth.continuous.continuousOn peak_smooth.contDiffOn
    (fun _ _ hz => peak_range hz) (fun _ ht => shell_geom ht)
  let V := volume.real (sublevel 1)
  have hV : 0 ≤ V := measureReal_nonneg
  let k : ℝ := 11 + 2 * C * V
  have hk : 10 < k := by dsimp [k]; nlinarith
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k + 1 := by positivity
  let τ := 1 - Real.exp (-k)
  have hτ : τ ∈ Ioo (9 / 10 : ℝ) 1 := thin_level hk
  obtain ⟨a, b, ha, hab, hb, hshell⟩ := band_of_shell hτ
  let A := band a b
  have hs : shell peak τ = A := hshell
  have hsub : A ⊆ sublevel 1 := fun _ hz => hz.2.trans hb
  let m := volume.real A
  have hm : 0 < m := by
    have hne := (band_connected ha.le hab).nonempty
    exact ENNReal.toReal_pos ((band_open a b).measure_pos volume hne).ne'
      (measure_ne_top_of_subset hsub (sublevel_finite 1))
  have hthin : A ⊆ band (k + 1)⁻¹ k⁻¹ := hs ▸ thin_shell hk0
  have hmle : m ≤ (k⁻¹ - (k + 1)⁻¹) * V :=
    band_vol_le (inv_pos.2 hk1) ((inv_lt_inv₀ hk1 hk0).2 (by linarith)) hthin
  have hcoordinate (i : Fin 2) : (∫ z in A, (z i)^2) ≤ C * m * m := by
    let L : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hi₁ : IntegrableOn (fun z : Plane => z i) A :=
      continuous_integrableOn L.continuous hsub
    have hi₂ : IntegrableOn (fun z : Plane => (z i)^2) A :=
      continuous_integrableOn (L.continuous.pow 2) hsub
    have hE : IntegrableOn (energy (fun z : Plane => z i)) A := by
      rw [coord_energy]
      exact continuous_integrableOn continuous_const hsub
    have hCd : ContDiffOn ℝ 1 (fun z : Plane => z i) A := L.contDiff.contDiffOn
    have hp := hP τ hτ (fun z => z i) (hs.symm ▸ hCd) (hs.symm ▸ hi₁)
      (hs.symm ▸ hi₂) (hs.symm ▸ hE)
    rw [hs, coord_energy, setIntegral_const, smul_eq_mul, mul_one] at hp
    have hmean : mean A (fun z => z i) = 0 := by simp [mean, A, integral_coord_zero]
    rw [hmean] at hp
    simpa [m, show (2 / ((2 : ℕ) : ℝ)) = 1 by norm_num] using hp
  have hq : (∫ z in A, q z) ≤ (2 * C * m) * m := by
    have hf (i : Fin 2) : IntegrableOn (fun z : Plane => (z i)^2) A := by
      exact continuous_integrableOn ((continuous_apply i).pow 2) hsub
    simp only [q, Fin.sum_univ_two]
    rw [integral_add (hf 0) (hf 1)]
    linarith [hcoordinate 0, hcoordinate 1]
  have hlow : (k + 1)⁻¹ * m ≤ (∫ z in A, q z) := by
    have hi := setIntegral_mono_on
      (continuous_integrableOn (f := fun _ => (k + 1)⁻¹) continuous_const hsub)
      (continuous_integrableOn q_smooth.continuous hsub) (band_open a b).measurableSet
      (fun z hz => (hthin hz).1.le)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hi
    exact hi
  have hi : (k + 1)⁻¹ ≤ 2 * C * m := le_of_mul_le_mul_right (hlow.trans hq) hm
  have hmul := mul_le_mul_of_nonneg_left hmle (show 0 ≤ 2*C by positivity)
  have hcalc : k⁻¹ - (k + 1)⁻¹ = k⁻¹ * (k + 1)⁻¹ := by
    field_simp [hk0.ne', hk1.ne']; ring
  rw [hcalc] at hmul
  have hh : 1 ≤ 2 * C * V * k⁻¹ := by
    apply le_of_mul_le_mul_right _ (inv_pos.2 hk1)
    simpa only [one_mul, mul_assoc, mul_left_comm, mul_comm] using hi.trans hmul
  have hkbound : k ≤ 2 * C * V := by
    rw [← div_eq_mul_inv] at hh
    simpa only [one_mul] using (le_div_iff₀ hk0).1 hh
  dsimp [k] at hkbound
  linarith
