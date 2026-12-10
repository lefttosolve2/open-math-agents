import OMAStatements.S_mo_154314

open Filter Set MeasureTheory ProbabilityTheory Real OMA.S_mo_154314
open scoped Topology BigOperators

namespace LognormalLimit

private noncomputable def exponent (a z : ℝ) := (a ^ 2 - 1) * log (1 + z / a) - a * z

private noncomputable def shape (a z : ℝ) := if -a < z then exp (exponent a z) else 0

private noncomputable def tilted (a z : ℝ) := if -a < z then exp (exponent a z - z) else 0

private noncomputable def normalShape (z : ℝ) := exp (-(z ^ 2) / 2)

private noncomputable def normalTilted (z : ℝ) := exp (-(z ^ 2) / 2 - z)

private theorem shape_nonneg (a z : ℝ) : 0 ≤ shape a z := by unfold shape; split_ifs <;> positivity

private theorem tilted_nonneg (a z : ℝ) : 0 ≤ tilted a z := by unfold tilted; split_ifs <;> positivity

private theorem shape_eq_exp_mul_tilted (a z : ℝ) : shape a z = exp z * tilted a z := by
  unfold shape tilted
  split_ifs with h
  · rw [← exp_add]; congr 1; ring
  · ring

private theorem exponent_derivative {a z : ℝ} (ha : 0 < a) (hz : -a < z) :
    HasDerivAt (exponent a) ((-1 - a * z) / (a + z)) z := by
  have hp : 0 < 1 + z / a := by
    have h : -1 < z / a := (lt_div_iff₀ ha).mpr (by linarith)
    linarith
  have hd := (((hasDerivAt_id z).div_const a).const_add 1).log hp.ne'
  have H := (hd.const_mul (a ^ 2 - 1)).sub ((hasDerivAt_id z).const_mul a)
  have hn : a + z ≠ 0 := by linarith
  convert H using 1 <;> first | rfl | (simp only [id_eq, mul_one]; field_simp [ha.ne', hn]; ring)

private theorem exponent_le {a z : ℝ} (ha : 1 ≤ a) (hz : -a < z) :
    exponent a z ≤ -z / a := by
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hs : 0 < 1 + z / a := by
    have h : -1 < z / a := (lt_div_iff₀ hap).mpr (by linarith)
    linarith
  have hlog : log (1 + z / a) ≤ z / a := by
    linarith [Real.log_le_sub_one_of_pos hs]
  have hmul := mul_le_mul_of_nonneg_left hlog (by nlinarith : 0 ≤ a ^ 2 - 1)
  unfold exponent
  have he : (a ^ 2 - 1) * (z / a) - a * z = -z / a := by
    field_simp
    ring
  linarith

private theorem tilted_left {a : ℝ} (ha : 2 ≤ a) : MonotoneOn (tilted a) (Iic (-1)) := by
  have hap : 0 < a := by linarith
  have hder (z : ℝ) (hz : -a < z) :
      HasDerivAt (fun z => exponent a z - z) (-(a + 1) * (z + 1) / (a + z)) z := by
    have hn : a + z ≠ 0 := by linarith
    convert (exponent_derivative hap hz).sub (hasDerivAt_id z) using 1 <;>
      first | rfl | (field_simp [hn] <;> ring)
  have hm : MonotoneOn (fun z => exponent a z - z) (Ioc (-a) (-1)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · intro z hz
      exact (hder z hz.1).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ioc] at hz
      exact (hder z hz.1).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ioc] at hz
      rw [(hder z hz.1).deriv]
      have hlo : -a < z := hz.1
      have hhi : z < -1 := hz.2
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
  intro x hx y hy hxy
  by_cases h : -a < x
  · have h' : -a < y := h.trans_le hxy
    simp only [tilted, if_pos h, if_pos h', exp_le_exp]
    exact hm ⟨h, hx⟩ ⟨h', hy⟩ hxy
  · rw [tilted, if_neg h]
    exact tilted_nonneg a y

private theorem tilted_right {a : ℝ} (ha : 2 ≤ a) : AntitoneOn (tilted a) (Ici (-1)) := by
  have hap : 0 < a := by linarith
  have hm : AntitoneOn (fun z => exponent a z - z) (Ici (-1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro z (hz : -1 ≤ z)
      exact ((exponent_derivative hap (by linarith : -a < z)).sub
        (hasDerivAt_id z)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz' : -1 < z := hz
      exact ((exponent_derivative hap (by linarith : -a < z)).sub
        (hasDerivAt_id z)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz' : -1 < z := hz
      have hd : HasDerivAt (fun z => exponent a z - z) ((-1 - a * z) / (a + z) - 1) z :=
        (exponent_derivative hap (by linarith : -a < z)).sub (hasDerivAt_id z)
      rw [hd.deriv, sub_nonpos, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ a + 1 by linarith) (show 0 ≤ z + 1 by linarith)]
  intro x (hx : -1 ≤ x) y (hy : -1 ≤ y) hxy
  rw [tilted, if_pos (by linarith : -a < y), tilted, if_pos (by linarith : -a < x), exp_le_exp]
  exact hm hx hy hxy

private theorem shape_bound {a : ℝ} (ha : 2 ≤ a) (z : ℝ) :
    shape a z ≤ exp (2 - |z| / 2) := by
  have hap : 0 < a := by linarith
  have hle := exponent_le (by linarith : 1 ≤ a) (by linarith : -a < -1)
  have hT : tilted a (-1) ≤ exp 2 := by
    rw [tilted, if_pos (by linarith : -a < -1), exp_le_exp]
    have hinv : 1 / a ≤ 1 := (div_le_iff₀ hap).mpr (by linarith)
    linarith
  by_cases hz : z ≤ -1
  · rw [shape_eq_exp_mul_tilted]
    calc
      _ ≤ exp z * tilted a (-1) := mul_le_mul_of_nonneg_left (tilted_left ha hz (show (-1 : ℝ) ≤ -1 from le_rfl) hz) (exp_nonneg _)
      _ ≤ exp z * exp 2 := mul_le_mul_of_nonneg_left hT (exp_nonneg _)
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp, abs_of_nonpos (by linarith : z ≤ 0)]
        linarith
  · by_cases hz' : z ≤ 1
    · have hza : -a < z := by linarith
      rw [shape, if_pos hza, exp_le_exp]
      have h := exponent_le (by linarith : 1 ≤ a) hza
      have hmax : -z / a ≤ 1 := (div_le_iff₀ hap).mpr (by linarith)
      have habs : |z| ≤ 1 := abs_le.mpr ⟨by linarith, hz'⟩
      linarith
    · have hz1 : 1 ≤ z := by linarith
      have hm : AntitoneOn (fun z => exponent a z + z / 2) (Ici 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici _)
        · intro t (ht : 1 ≤ t)
          exact ((exponent_derivative hap (by linarith : -a < t)).add
            ((hasDerivAt_id t).div_const 2)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht' : 1 < t := ht
          exact ((exponent_derivative hap (by linarith : -a < t)).add
            ((hasDerivAt_id t).div_const 2)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht' : 1 < t := ht
          have hd : HasDerivAt (fun z => exponent a z + z / 2)
              ((-1 - a * t) / (a + t) + 1 / 2) t :=
            (exponent_derivative hap (by linarith : -a < t)).add ((hasDerivAt_id t).div_const 2)
          rw [hd.deriv]
          have hh : (-1 - a * t) / (a + t) ≤ -(1 / 2 : ℝ) := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [mul_nonneg (show 0 ≤ a - 2 by linarith) (show 0 ≤ t - 1 by linarith)]
          linarith
      have hmono := hm (show (1 : ℝ) ≤ 1 from le_rfl) hz1 hz1
      have hE : exponent a 1 ≤ 0 :=
        (exponent_le (by linarith) (by linarith)).trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hap.le)
      rw [shape, if_pos (by linarith : -a < z), exp_le_exp, abs_of_nonneg (by linarith : 0 ≤ z)]
      linarith


private noncomputable def scale (k : ℕ) := sqrt ((k : ℝ) / 2)

private theorem scale_limit : Tendsto scale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))

private theorem log_residual {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |log (1 + u) - u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  have hh : |-u| < 1 := by rw [abs_neg]; linarith
  have T := Real.abs_log_sub_add_sum_range_le hh 2
  have hsum : (∑ i ∈ Finset.range 2, (-u) ^ (i + 1) / ((i : ℝ) + 1)) + log (1 - -u) =
      log (1 + u) - u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, pow_two]
    ring
  rw [hsum, abs_neg] at T
  change _ ≤ |u| ^ 3 / (1 - |u|) at T
  apply T.trans
  rw [div_le_iff₀ (by linarith)]
  have hp := mul_nonneg (pow_nonneg (abs_nonneg u) 3) (show 0 ≤ 1 - 2 * |u| by linarith)
  nlinarith

private theorem exponent_error {a R z : ℝ} (ha : 1 ≤ a) (hR : 0 ≤ R) (hAR : 2 * R ≤ a)
    (hz : |z| ≤ R) :
    |exponent a z - (-(z ^ 2) / 2)| ≤ (2 * R ^ 3 + R + R ^ 2 / 2) / a := by
  have hap : 0 < a := by linarith
  let u := z / a
  let rem := log (1 + u) - u + u ^ 2 / 2
  have hU : |u| ≤ R / a := by
    change |z / a| ≤ R / a
    rw [abs_div, abs_of_pos hap]
    exact div_le_div_of_nonneg_right hz hap.le
  have hUhalf : |u| ≤ 1 / 2 := hU.trans ((div_le_iff₀ hap).mpr (by linarith))
  have hrem : |rem| ≤ 2 * (R / a) ^ 3 :=
    (log_residual hUhalf).trans (by gcongr)
  have hrewrite : exponent a z - (-(z ^ 2) / 2) =
      (a ^ 2 - 1) * rem + (u ^ 2 / 2 - u) := by
    unfold exponent rem u
    field_simp
    ring
  rw [hrewrite]
  have hnonneg : 0 ≤ a ^ 2 - 1 := by nlinarith
  have hp₁ : |(a ^ 2 - 1) * rem| ≤ (2 * R ^ 3) / a := by
    rw [abs_mul, abs_of_nonneg hnonneg]
    calc
      _ ≤ a ^ 2 * (2 * (R / a) ^ 3) := by gcongr <;> linarith
      _ = _ := by field_simp
  have hp₂ : |u ^ 2 / 2 - u| ≤ (R + R ^ 2 / 2) / a := by
    have hsq : u ^ 2 ≤ (R / a) ^ 2 := by rw [← sq_abs]; gcongr
    have hsq' : (R / a) ^ 2 ≤ R ^ 2 / a := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hap]
      nlinarith [mul_nonneg (sq_nonneg R) (show 0 ≤ a ^ 2 - a by nlinarith)]
    calc
      _ ≤ u ^ 2 / 2 + |u| := by
        have hh := abs_sub_le (u ^ 2 / 2) 0 u
        rwa [sub_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)] at hh
      _ ≤ _ := by
        rw [add_div, div_right_comm (R ^ 2) 2 a]
        exact add_le_add (div_le_div_of_nonneg_right (hsq.trans hsq') (by norm_num)) hU |>.trans_eq (add_comm _ _)
  have hh := abs_add_le ((a ^ 2 - 1) * rem) (u ^ 2 / 2 - u)
  rw [add_assoc, add_div]
  exact hh.trans (add_le_add hp₁ hp₂)

private theorem local_uniform (b R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun k z => if -scale k < z then exp (exponent (scale k) z - b * z) else 0)
      (fun z => exp (-(z ^ 2) / 2 - b * z)) atTop (Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M := R ^ 2 / 2 + |b| * R + 1
  have hUC := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (f := exp) (continuous_exp.continuousOn :
      ContinuousOn exp (Icc (-M) M)))) ε hε
  obtain ⟨δ, hδ, hu⟩ := hUC
  let D := 2 * R ^ 3 + R + R ^ 2 / 2
  let A := max (2 * R + 1) (max 1 (D / min δ 1 + 1))
  have hA := scale_limit.eventually_ge_atTop A
  filter_upwards [hA] with k hk z hz
  have hka : 1 ≤ scale k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkd : D / min δ 1 < scale k := by
    have hh := (le_max_right (1 : ℝ) (D / min δ 1 + 1)).trans ((le_max_right _ _).trans hk)
    linarith
  have hkr : 2 * R + 1 ≤ scale k := (le_max_left _ _).trans hk
  have hzp : |z| ≤ R := abs_le.mpr hz
  have hpos : -scale k < z := by linarith [hz.1]
  rw [if_pos hpos]
  have hE := exponent_error hka hR (by linarith) hzp
  change _ ≤ D / scale k at hE
  have hδ' : 0 < min δ 1 := lt_min hδ zero_lt_one
  have herr : |exponent (scale k) z - (-(z ^ 2) / 2)| < min δ 1 :=
    hE.trans_lt ((div_lt_iff₀ (by linarith : 0 < scale k)).mpr (by
      have hh := (div_lt_iff₀ hδ').mp hkd
      rwa [mul_comm] at hh))
  have hbase : |-(z ^ 2) / 2 - b * z| ≤ M - 1 := by
    have hs : z ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; gcongr
    have hh := abs_sub_le (-(z ^ 2) / 2) 0 (b * z)
    rw [sub_zero, zero_sub, abs_neg (b * z)] at hh
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg z), abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul] at hh
    have hm := mul_le_mul_of_nonneg_left hzp (abs_nonneg b)
    dsimp [M]
    linarith
  have hbnd : (-(z ^ 2) / 2 - b * z) ∈ Icc (-M) M := abs_le.mp (by linarith)
  have hdiff : |exponent (scale k) z - b * z - (-(z ^ 2) / 2 - b * z)| < min δ 1 := by
    convert herr using 2
    ring
  have hnew : exponent (scale k) z - b * z ∈ Icc (-M) M := by
    apply abs_le.mp
    have h := abs_sub_le (exponent (scale k) z - b * z) (-(z ^ 2) / 2 - b * z) 0
    simp only [sub_zero] at h
    have h' := hdiff.trans_le (min_le_right _ _)
    linarith
  apply hu _ hbnd _ hnew
  rw [dist_comm, Real.dist_eq]
  exact hdiff.trans_le (min_le_left _ _)


private theorem shape_pointwise (z : ℝ) :
    Tendsto (fun k => shape (scale k) z) atTop (𝓝 (normalShape z)) := by
  simpa [shape, normalShape] using
    (local_uniform 0 |z| (abs_nonneg z)).tendsto_at (x := z) (abs_le.mp le_rfl)

private theorem majorant_integrable : Integrable (fun z : ℝ => exp (2 - |z| / 2)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_congr_fun (fun z hz => ?_) measurableSet_Iic).mpr
      ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).const_mul (exp 2))
    rw [← exp_add, abs_of_nonpos hz]
    congr 1
    ring
  · refine (integrableOn_congr_fun (fun z hz => ?_) measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).const_mul (exp 2))
    rw [← exp_add, abs_of_pos hz]
    congr 1
    ring

private theorem normalization_limit :
    Tendsto (fun k => ∫ z, shape (scale k) z) atTop (𝓝 (sqrt (2 * π))) := by
  have hnormal : (∫ z, normalShape z) = sqrt (2 * π) := by
    calc
      _ = ∫ z : ℝ, exp (-(1 / 2) * z ^ 2) := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => congrArg exp (by ring)
      _ = sqrt (2 * π) := by rw [integral_gaussian]; congr 1; ring
  rw [← hnormal]
  apply tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => exp (2 - |z| / 2))
  · exact Eventually.of_forall fun k => (show Measurable (shape (scale k)) by
      unfold shape
      apply Measurable.ite (measurableSet_Ioi (a := -scale k))
      · unfold exponent; fun_prop
      · exact measurable_const).aestronglyMeasurable
  · filter_upwards [scale_limit.eventually_ge_atTop 2] with k hk
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (shape_nonneg _ _)]
      exact shape_bound hk z
  · exact majorant_integrable
  · exact ae_of_all _ shape_pointwise

private theorem normal_tail {R z : ℝ} (hR : 4 ≤ R) (hz : R ≤ |z|) :
    normalTilted z ≤ exp (-R) := by
  unfold normalTilted
  rw [exp_le_exp]
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h] at hz
    nlinarith
  · rw [abs_of_nonpos h.le] at hz
    nlinarith [mul_nonneg (show 0 ≤ -z - 4 by linarith) (show 0 ≤ -z by linarith)]

private theorem tilted_uniform :
    TendstoUniformly (fun k => tilted (scale k)) normalTilted atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let R := max 4 (-log (ε / 8) + 1)
  have hR : 4 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  have hsmall : exp (-R) < ε / 8 := by
    have h := le_max_right (4 : ℝ) (-log (ε / 8) + 1)
    rw [← exp_log (by positivity : 0 < ε / 8), exp_lt_exp]
    linarith
  have hCompact : TendstoUniformlyOn (fun k => tilted (scale k)) normalTilted atTop (Icc (-R) R) := by
    change TendstoUniformlyOn (fun k z => tilted (scale k) z) (fun z => normalTilted z) _ _
    simpa only [tilted, normalTilted, one_mul] using local_uniform 1 R hR0
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hCompact (ε / 4) (by positivity),
    scale_limit.eventually_ge_atTop 2] with k hc hk z
  have hleft : -R ∈ Icc (-R) R := ⟨le_rfl, by linarith⟩
  have hright : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  have hend (t : ℝ) (ht : t ∈ Icc (-R) R) (habs : R ≤ |t|) :
      tilted (scale k) t < ε / 4 + ε / 8 := by
    have h := hc t ht
    rw [Real.dist_eq] at h
    have h' := normal_tail hR habs
    have h'' := neg_abs_le (normalTilted t - tilted (scale k) t)
    linarith
  by_cases h : z ∈ Icc (-R) R
  · exact (hc z h).trans (by linarith)
  · have jout : z ≤ -R ∨ R ≤ z := by
      simp only [mem_Icc, not_and_or] at h
      exact h.imp (fun h' => le_of_lt (lt_of_not_ge h')) (fun h' => le_of_lt (lt_of_not_ge h'))
    have hb : tilted (scale k) z < ε / 4 + ε / 8 := by
      rcases jout with hl | hr
      · apply lt_of_le_of_lt (tilted_left hk (by show z ≤ -1; linarith)
          (by show -R ≤ -1; linarith) hl)
        exact hend (-R) hleft (by rw [abs_neg, abs_of_nonneg hR0])
      · apply lt_of_le_of_lt (tilted_right hk (by show -1 ≤ R; linarith)
          (by show -1 ≤ z; linarith) hr)
        exact hend R hright (le_abs_self _)
    have hza : R ≤ |z| := jout.elim (fun hl => by linarith [neg_abs_le z])
      (fun hr => hr.trans (le_abs_self _))
    have hnorm := (normal_tail hR hza).trans_lt hsmall
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [tilted_nonneg (scale k) z, exp_nonneg (-(z ^ 2) / 2 - z),
      (show 0 ≤ normalTilted z from exp_nonneg _)]


private noncomputable def raw (a z : ℝ) :=
  (2 * a) * gammaPDFReal (a ^ 2) (1 / 2) (2 * a ^ 2 + (2 * a) * z)

private theorem raw_integral (a : ℝ) (ha : 0 < a) : (∫ z, raw a z) = 1 := by
  let g : ℝ → ℝ := gammaPDFReal (a ^ 2) (1 / 2)
  have hG : (∫ z, g z) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (gammaPDFReal_nonneg (by positivity) (by norm_num)))
      ((measurable_gammaPDFReal _ _).aestronglyMeasurable)]
    change ENNReal.toReal (∫⁻ z, gammaPDF (a ^ 2) (1 / 2) z) = 1
    rw [lintegral_gammaPDF_eq_one (by positivity) (by norm_num), ENNReal.toReal_one]
  change (∫ z : ℝ, (2 * a) * g (2 * a ^ 2 + (2 * a) * z)) = 1
  rw [integral_const_mul]
  simp_rw [add_comm (2 * a ^ 2)]
  rw [Measure.integral_comp_mul_left (g := fun y => g (y + 2 * a ^ 2)),
    integral_add_right_eq_self, hG, abs_of_nonneg (by positivity), smul_eq_mul, mul_one]
  exact mul_inv_cancel₀ (by positivity)

private theorem raw_factor (a z : ℝ) (ha : 2 ≤ a) : raw a z = raw a 0 * shape a z := by
  have hap : 0 < a := by linarith
  have hk : 0 < 2 * a ^ 2 := by positivity
  have h0 : raw a 0 =
      (2 * a) * ((1 / 2 : ℝ) ^ (a ^ 2) / Gamma (a ^ 2) *
        (2 * a ^ 2) ^ (a ^ 2 - 1) * exp (-(a ^ 2))) := by
    rw [raw, mul_zero, add_zero, gammaPDFReal, if_pos hk.le]
    ring_nf
  rw [h0, raw, gammaPDFReal, shape]
  have harg : 2 * a ^ 2 + (2 * a) * z = (2 * a ^ 2) * (1 + z / a) := by
    field_simp
  rcases lt_trichotomy (-a) z with h | h | h
  · have hp : 0 < 1 + z / a := by
      have hh := (lt_div_iff₀ hap).mpr (show (-1 : ℝ) * a < z by linarith)
      linarith
    rw [if_pos h, if_pos (by rw [harg]; positivity), exponent]
    have hr : ((2 * a ^ 2 + (2 * a) * z) : ℝ) ^ (a ^ 2 - 1) =
        (2 * a ^ 2) ^ (a ^ 2 - 1) * exp ((a ^ 2 - 1) * log (1 + z / a)) := by
      rw [harg, mul_rpow hk.le hp.le, rpow_def_of_pos hp, mul_comm (log _)]
    have hexp : exp ((a ^ 2 - 1) * log (1 + z / a) - a * z) =
        exp ((a ^ 2 - 1) * log (1 + z / a)) * exp (-(a * z)) := by rw [← exp_add]; rfl
    rw [hr, show -(1 / 2 * (2 * a ^ 2 + 2 * a * z)) = -(a ^ 2) + -(a * z) by ring,
      exp_add, hexp]
    ring
  · subst z
    rw [if_neg (lt_irrefl _), show (2 * a ^ 2 + (2 * a) * -a : ℝ) = 0 by ring,
      if_pos (le_refl 0), zero_rpow (by nlinarith : a ^ 2 - 1 ≠ 0)]
    ring
  · rw [if_neg (by linarith : ¬ -a < z), if_neg (by
      have hh : 0 < a * (-a - z) := mul_pos hap (by linarith)
      nlinarith)]
    ring

private theorem normalization_identity {a : ℝ} (ha : 2 ≤ a) :
    raw a 0 = (∫ z, shape a z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← integral_const_mul]
  calc
    _ = ∫ z, raw a z := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => (raw_factor a z ha).symm
    _ = 1 := raw_integral a (by linarith)


private theorem tilted_global_bound {a : ℝ} (ha : 2 ≤ a) (z : ℝ) : |tilted a z| ≤ exp 2 := by
  rw [abs_of_nonneg (tilted_nonneg _ _)]
  have hmode : tilted a (-1) ≤ exp 2 := by
    rw [tilted, if_pos (by linarith : -a < -1), exp_le_exp]
    have h := exponent_le (by linarith : 1 ≤ a) (by linarith : -a < -1)
    have hinv : 1 / a ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  rcases le_or_gt z (-1) with h | h
  · exact (tilted_left ha h (show (-1 : ℝ) ≤ -1 from le_rfl) h).trans hmode
  · exact (tilted_right ha (show (-1 : ℝ) ≤ -1 from le_rfl) h.le h.le).trans hmode

private theorem density_eq (k : ℕ) {x : ℝ} (hx : 0 < x) (hk : 2 ≤ scale k) :
    expChiPDF k x = (∫ z, shape (scale k) z)⁻¹ * tilted (scale k) (log x) := by
  have hs : scale k ^ 2 = (k : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hs' : 2 * scale k ^ 2 = (k : ℝ) := by linarith
  have hs'' : sqrt (2 * (k : ℝ)) = 2 * scale k := by
    unfold scale
    rw [← show sqrt 4 = 2 by norm_num, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    ring
  calc
    _ = x⁻¹ * raw (scale k) (log x) := by
      rw [expChiPDF, if_pos hx, raw, hs', hs, hs'']
      ring
    _ = _ := by
      rw [raw_factor _ _ hk, normalization_identity hk, shape_eq_exp_mul_tilted, exp_log hx]
      field_simp

private theorem normal_density_eq {x : ℝ} (hx : 0 < x) :
    standardLognormalPDF x = (sqrt (2 * π))⁻¹ * normalTilted (log x) := by
  rw [standardLognormalPDF, if_pos hx, normalTilted, exp_sub, exp_log hx]
  ring

end LognormalLimit

open LognormalLimit in
theorem OMA.solution : type_of% @OMA.S_mo_154314.main := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let C := sqrt (2 * π)
  have hC : 0 < C := by unfold C; positivity
  let N (k : ℕ) := ∫ z, shape (scale k) z
  have hInv : Tendsto (fun k => (N k)⁻¹) atTop (𝓝 C⁻¹) := normalization_limit.inv₀ hC.ne'
  have h₁ := Metric.tendsto_nhds.mp hInv (ε / (2 * exp 2)) (by positivity)
  have h₂ := Metric.tendstoUniformly_iff.mp tilted_uniform (ε * C / 2) (by positivity)
  filter_upwards [scale_limit.eventually_ge_atTop 2, h₁, h₂] with k hk hI ht x
  by_cases hx : 0 < x
  · rw [normal_density_eq hx, density_eq k hx hk, Real.dist_eq]
    let z := log x
    change |C⁻¹ * normalTilted z - (N k)⁻¹ * tilted (scale k) z| < ε
    have hD := ht z
    rw [Real.dist_eq] at hD hI
    have hE := tilted_global_bound hk z
    have hi' : |C⁻¹ - (N k)⁻¹| < ε / (2 * exp 2) := by rwa [abs_sub_comm]
    have heq : C⁻¹ * normalTilted z - (N k)⁻¹ * tilted (scale k) z =
        C⁻¹ * (normalTilted z - tilted (scale k) z) +
        (C⁻¹ - (N k)⁻¹) * tilted (scale k) z := by ring
    rw [heq]
    calc
      _ ≤ |C⁻¹ * (normalTilted z - tilted (scale k) z)| +
        |(C⁻¹ - (N k)⁻¹) * tilted (scale k) z| := abs_add_le _ _
      _ < C⁻¹ * (ε * C / 2) + (ε / (2 * exp 2)) * exp 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hC)]
        exact add_lt_add (mul_lt_mul_of_pos_left hD (inv_pos.mpr hC))
          ((mul_le_mul_of_nonneg_left hE (abs_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_right hi' (exp_pos _)))
      _ = ε := by field_simp; ring
  · simpa [expChiPDF, standardLognormalPDF, hx] using hε
