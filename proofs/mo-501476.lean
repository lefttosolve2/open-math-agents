import OMAStatements.S_mo_501476

open MeasureTheory Set Real
open scoped ENNReal

namespace OMA

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Space n) 1

lemma polarInt {m : ℕ} {f : Space (m+1) → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ u : Sphere (m+1), (∫ r in Ioi (0 : ℝ), r ^ m * f (r • u.val))
      ∂(volume : Measure (Space (m+1))).toSphere := by
  let μ : Measure (Space (m+1)) := volume
  let e := (homeomorphUnitSphereProd (Space (m+1))).toMeasurableEquiv
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (Space (m+1)) - 1 = m := by simp
  rw [hdim] at hmp
  have hmp' := MeasurePreserving.symm (e := e) hmp
  have hRes : Integrable (fun x : ({(0 : Space (m+1))}ᶜ : Set _ ) => f x.val) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hProd : Integrable (fun z => f (e.symm z).val) (μ.toSphere.prod (Measure.volumeIoiPow m)) :=
    (hmp'.integrable_comp_emb e.symm.measurableEmbedding).mpr hRes
  calc
    _ = ∫ x : ({(0 : Space (m+1))}ᶜ : Set _), f x.val ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ z, f (e.symm z).val ∂(μ.toSphere.prod (Measure.volumeIoiPow m)) :=
      (hmp'.integral_comp' (fun x => f x.val)).symm
    _ = _ := by
      rw [integral_prod _ hProd]
      congr 1
      funext u
      change (∫ r : Ioi (0 : ℝ), f (r.val • u.val) ∂Measure.volumeIoiPow m) = _
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul]
      · rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r ^ m) • f (r • u.val))]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), smul_eq_mul]
      · fun_prop

lemma gaussianMoment {m : ℕ} (i : Fin (m+1)) (q : ℝ) (hq : 0 < q) :
    Integrable (fun x : Space (m+1) => (max (x i) 0) ^ q * exp (-‖x‖ ^ 2)) ∧
      (∫ x : Space (m+1), (max (x i) 0) ^ q * exp (-‖x‖ ^ 2)) =
      (1 / 2) * Gamma ((q + 1) / 2) * Real.pi ^ ((m : ℝ) / 2) := by
  classical
  let g (x : ℝ) := exp (-x ^ 2)
  let h (x : ℝ) := (max x 0) ^ q * g x
  have hh : h = (Ioi (0 : ℝ)).indicator (fun x => x ^ q * g x) := by
    funext x
    by_cases hx : 0 < x
    · simp [h, hx, max_eq_left hx.le, mem_Ioi]
    · simp [h, hx, max_eq_right (le_of_not_gt hx), Real.zero_rpow hq.ne', mem_Ioi]
  have hgInt : Integrable g := by simpa [g] using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hhInt : Integrable h := by
    rw [hh, integrable_indicator_iff measurableSet_Ioi]
    simpa [g, Real.rpow_two] using integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := q) (by linarith) (by norm_num)
  have hgEval : (∫ x, g x) = Real.sqrt Real.pi := by
    simpa [g] using integral_gaussian 1
  have hhEval : (∫ x, h x) = (1 / 2) * Gamma ((q + 1) / 2) := by
    rw [hh, integral_indicator measurableSet_Ioi]
    simpa [g, Real.rpow_two] using integral_rpow_mul_exp_neg_rpow (p := 2) (q := q) (by norm_num) (by linarith)
  let F (j : Fin (m+1)) := if j = i then h else g
  have hF (x : Space (m+1)) :
      (∏ j, F j (x j)) = (max (x i) 0) ^ q * exp (-‖x‖ ^ 2) := by
    have H (j : Fin (m+1)) : F j (x j) = (if j = i then (max (x i) 0) ^ q else 1) * g (x j) := by
      by_cases hj : j = i <;> simp [F, h, hj]
    simp_rw [H, Finset.prod_mul_distrib]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp only [Finset.filter_eq', Finset.mem_univ, if_true, Finset.card_singleton, pow_one]
    simp only [g, ← Real.exp_sum]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs]
  let e := (MeasurableEquiv.toLp 2 (Fin (m+1) → ℝ)).symm
  have hp : MeasurePreserving e volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  have hfun : (fun x : Fin (m+1) → ℝ => ∏ j, F j (x j)) ∘ e =
      (fun x : Space (m+1) => (max (x i) 0) ^ q * exp (-‖x‖ ^ 2)) := funext hF
  constructor
  · rw [← hfun]
    apply (hp.integrable_comp_emb e.measurableEmbedding).mpr
    exact Integrable.fintype_prod (fun j => by by_cases hj : j = i <;> simp [F, hj, hhInt, hgInt])
  · rw [← hfun]
    change (∫ x : Space (m+1), (fun y : Fin (m+1) → ℝ => ∏ j, F j (y j)) (e x)) = _
    rw [hp.integral_comp' (fun y : Fin (m+1) → ℝ => ∏ j, F j (y j)), integral_fintype_prod_volume_eq_prod]
    have H (j : Fin (m+1)) : (∫ x, F j x) = if j = i then (∫ x, h x) else (∫ x, g x) := by
      by_cases hj : j = i <;> simp [F, hj]
    have hgpow : (Real.sqrt Real.pi) ^ m = Real.pi ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m, ← Real.rpow_mul Real.pi_nonneg]
      congr 1
      ring
    simp_rw [H, Finset.prod_ite, Finset.prod_const]
    simp [Finset.filter_eq', Finset.filter_ne', Finset.card_erase_of_mem, hhEval, hgEval, hgpow]

lemma sphereMoment {m : ℕ} (i : Fin (m+1)) (q : ℝ) (hq : 0 < q) :
    (∫ u : Sphere (m+1), (max (u.val i) 0) ^ q ∂(volume : Measure (Space (m+1))).toSphere) =
      Real.pi ^ ((m : ℝ) / 2) * Gamma ((q + 1) / 2) / Gamma (((m : ℝ) + q + 1) / 2) := by
  have hgau := gaussianMoment i q hq
  have H := (polarInt hgau.1).symm.trans hgau.2
  have he (u : Sphere (m+1)) :
      (∫ r in Ioi (0 : ℝ), r ^ m * ((max ((r • u.val) i) 0) ^ q * exp (-‖r • u.val‖ ^ 2))) =
        (max (u.val i) 0) ^ q * ((1 / 2) * Gamma (((m : ℝ) + q + 1) / 2)) := by
    have hu : ‖u.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.property
    rw [← integral_rpow_mul_exp_neg_rpow (p := 2) (q := (m : ℝ) + q) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    change r ^ m * ((max (r * u.val i) 0) ^ q * exp (-‖r • u.val‖ ^ 2)) =
      (max (u.val i) 0) ^ q * (r ^ ((m : ℝ) + q) * exp (-r ^ (2 : ℝ)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr', hu, mul_one,
      ← mul_zero r, ← mul_max_of_nonneg _ _ hr'.le, Real.mul_rpow hr'.le (le_max_right _ _)]
    simp only [mul_zero, Real.rpow_two, Real.rpow_add hr', Real.rpow_natCast]
    ring
  simp_rw [he, integral_mul_const] at H
  have hp : 0 < ((m : ℝ) + q + 1) / 2 := by positivity
  have hg := Real.Gamma_pos_of_pos hp
  apply (eq_div_iff hg.ne').2
  linarith only [H]

abbrev Drop {m : ℕ} (i : Fin (m+1)) (R : ℝ) :=
  {x : Space (m+1) | ‖x‖ ^ (m+1) < x i * R ^ m}

lemma dropFacts {m : ℕ} (hm : 0 < m) (i : Fin (m+1)) {R : ℝ} (hR : 0 < R)
    {x : Space (m+1)} (hx : x ∈ Drop i R) : 0 < x i ∧ ‖x‖ < R := by
  change ‖x‖ ^ (m+1) < x i * R ^ m at hx
  have hp : 0 < x i := pos_of_mul_pos_left ((pow_nonneg (norm_nonneg _) _).trans_lt hx) (by positivity)
  have hle : x i ≤ ‖x‖ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
  have hx' := hx.trans_le (mul_le_mul_of_nonneg_right hle (pow_nonneg hR.le _))
  rw [pow_succ', mul_lt_mul_iff_of_pos_left (hp.trans_le hle), pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le hm.ne'] at hx'
  exact ⟨hp, hx'⟩

lemma dropIntegrable {m : ℕ} (hm : 0 < m) (i : Fin (m+1)) {R : ℝ} (hR : 0 < R) :
    Integrable ((Drop i R).indicator (fun x => x i / ‖x‖ ^ (m+1))) := by
  have hD : MeasurableSet (Drop i R) := measurableSet_lt (by fun_prop) ((PiLp.continuous_apply 2 _ i).measurable.mul_const _)
  have hbase : IntegrableOn (fun x : Space (m+1) => (‖x‖ ^ m)⁻¹) (Metric.ball 0 R) := by
    apply (integrableOn_fun_norm_addHaar (volume : Measure (Space (m+1))) (f := fun r => (r ^ m)⁻¹)).mpr
    have hdim : Module.finrank ℝ (Space (m+1)) - 1 = m := by simp
    rw [hdim]
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 R) := integrableOn_const (by simp [Real.volume_Ioo])
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp [smul_eq_mul, (pow_pos hr.1 m).ne']
  have hi := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hbase
  refine hi.mono' (((PiLp.continuous_apply 2 _ i).measurable.div (by fun_prop)).indicator hD).aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ Drop i R
  · obtain ⟨hp, hb⟩ := dropFacts hm i hR hx
    rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Metric.ball (0 : Space (m+1)) R by simpa [Metric.mem_ball, dist_zero_right] using hb),
      Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hp.le, abs_of_nonneg (norm_nonneg _), pow_succ']
    have hle : x i ≤ ‖x‖ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
    have hp' : 0 < ‖x‖ := hp.trans_le hle
    calc
      _ ≤ ‖x‖ / (‖x‖ * ‖x‖ ^ m) := div_le_div_of_nonneg_right hle (by positivity)
      _ = _ := by field_simp
  · rw [indicator_of_notMem hx, norm_zero]
    by_cases hb : x ∈ Metric.ball (0 : Space (m+1)) R
    · rw [indicator_of_mem hb]; positivity
    · rw [indicator_of_notMem hb]

lemma rayIntegral {m : ℕ} (hm : 0 < m) (i : Fin (m+1)) {R : ℝ} (hR : 0 < R) (u : Sphere (m+1)) :
    (∫ r in Ioi (0 : ℝ), r ^ m * (Drop i R).indicator (fun x => x i / ‖x‖ ^ (m+1)) (r • u.val)) =
      R * (max (u.val i) 0) ^ (1 + 1 / (m : ℝ)) := by
  let a := max (u.val i) 0
  let B := R * a ^ (1 / (m : ℝ))
  have ha : 0 ≤ a := le_max_right _ _
  have hB : 0 ≤ B := by positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpow : B ^ m = R ^ m * a := by
    dsimp only [B]
    rw [mul_pow, ← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha, one_div_mul_cancel hm'.ne', Real.rpow_one]
  have hu : ‖u.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.property
  have H (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ m * (Drop i R).indicator (fun x => x i / ‖x‖ ^ (m+1)) (r • u.val) =
        (Iio B).indicator (fun _ => a) r := by
    have hr' : 0 < r := hr
    have hru : ‖r • u.val‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr']
    have hcoord : (r • u.val) i = r * u.val i := rfl
    have he : r • u.val ∈ Drop i R ↔ r < B := by
      change ‖r • u.val‖ ^ (m+1) < (r • u.val) i * R ^ m ↔ _
      rw [hru, hcoord, pow_succ', mul_assoc, mul_lt_mul_iff_of_pos_left hr', ← pow_lt_pow_iff_left₀ hr'.le hB hm.ne', hpow]
      by_cases h : 0 ≤ u.val i
      · simp [a, max_eq_left h, mul_comm]
      · have h1 : u.val i * R ^ m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)
        simp only [a, max_eq_right (le_of_not_ge h), mul_zero]
        exact iff_of_false (not_lt_of_ge (h1.trans (pow_nonneg hr'.le m))) (not_lt_of_ge (pow_nonneg hr'.le m))
    by_cases hb : r < B
    · rw [indicator_of_mem (he.mpr hb), indicator_of_mem (mem_Iio.mpr hb), hcoord, hru, pow_succ']
      have hua : 0 < u.val i := by
        have hipp := he.mpr hb
        change ‖r • u.val‖ ^ (m+1) < (r • u.val) i * R ^ m at hipp
        rw [hcoord, hru, pow_succ', mul_assoc, mul_lt_mul_iff_of_pos_left hr'] at hipp
        exact pos_of_mul_pos_left ((pow_pos hr' _).trans hipp) (by positivity)
      rw [show a = u.val i by exact max_eq_left hua.le]
      field_simp
    · rw [indicator_of_notMem (mt he.mp hb), indicator_of_notMem (show r ∉ Iio B from hb), mul_zero]
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iio B).indicator (fun _ => a) r := setIntegral_congr_fun measurableSet_Ioi H
    _ = a * B := by
      rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const, Real.volume_real_Ioo_of_le hB, sub_zero, smul_eq_mul, mul_comm]
    _ = _ := by
      by_cases ha' : 0 < a
      · rw [Real.rpow_add ha', Real.rpow_one]
        dsimp only [B]
        ring
      · have haz : a = 0 := le_antisymm (le_of_not_gt ha') ha
        change a * (R * a ^ (1 / (m : ℝ))) = R * a ^ (1 + 1 / (m : ℝ))
        rw [haz, zero_mul, Real.zero_rpow (by positivity : (1 + 1 / (m : ℝ)) ≠ 0), mul_zero]

lemma dropIntegral {m : ℕ} (hm : 0 < m) (i : Fin (m+1)) {R : ℝ} (hR : 0 < R) :
    (∫ x, (Drop i R).indicator (fun y => y i / ‖y‖ ^ (m+1)) x) =
      R * (π ^ ((m : ℝ) / 2) * Gamma ((1 + 1 / (m : ℝ) + 1) / 2) /
        Gamma (((m : ℝ) + (1 + 1 / (m : ℝ)) + 1) / 2)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [polarInt (dropIntegrable hm i hR)]
  calc
    _ = ∫ u : Sphere (m+1), R * (max (u.val i) 0) ^ (1 + 1 / (m : ℝ))
        ∂(volume : Measure (Space (m+1))).toSphere := by
      congr 1
      funext u
      exact rayIntegral hm i hR u
    _ = _ := by
      rw [integral_const_mul, sphereMoment i _ (by positivity)]

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_501476.main := by
  intro n hn V hV
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro d i K C S
  have hm : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd : d = (m : ℝ) + 1 := by simp [d]
  have hd' : 1 < d := by linarith
  have hd0 : 0 < d := by linarith
  have hden : 0 < 2 * d - 2 := by linarith
  have hG : 0 < Gamma (d ^ 2 / (2 * d - 2)) := Real.Gamma_pos_of_pos (div_pos (pow_pos hd0 _) hden)
  have hK : 0 < K := by
    dsimp only [K]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (div_pos (by linarith) hden))) (mul_pos hd0 hG)
  let R := K ^ (-(1 / d)) * V ^ (1 / d)
  have hR : 0 < R := by positivity
  have hRm : R ^ m = K ^ (1 / d - 1) * V ^ (1 - 1 / d) := by
    dsimp only [R]
    rw [← Real.rpow_natCast, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK.le, ← Real.rpow_mul hV.le]
    have he : (1 / d) * (m : ℝ) = 1 - 1 / d := by field_simp; linarith
    rw [neg_mul, he]
    congr 2 <;> ring
  have hS : S = Drop i R := by
    ext x
    change (‖x‖ ^ (m+1) < x i * K ^ (1 / d - 1) * V ^ (1 - 1 / d) ∧ 0 ≤ x i ∧ x i ≤ R) ↔ _
    rw [mul_assoc, ← hRm]
    refine ⟨And.left, fun hx => ⟨hx, (dropFacts hm i hR hx).1.le, ?_⟩⟩
    have hle : x i ≤ ‖x‖ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
    exact hle.trans (dropFacts hm i hR hx).2.le
  have hden' : 2 * ((m : ℝ) + 1) - 2 = 2 * (m : ℝ) := by ring
  have h1 : (1 + 1 / (m : ℝ) + 1) / 2 = (2 * d - 1) / (2 * d - 2) := by
    rw [hd, hden']; field_simp [hm'.ne'] <;> ring
  have h2 : ((m : ℝ) + (1 + 1 / (m : ℝ)) + 1) / 2 = d ^ 2 / (2 * d - 2) := by
    rw [hd, hden']; field_simp [hm'.ne'] <;> ring
  have h3 : (m : ℝ) / 2 = (d - 1) / 2 := by rw [hd]; ring
  have hC : 0 < C := by
    dsimp only [C]
    exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have h4 : π ^ ((m : ℝ) / 2) * Gamma ((1 + 1 / (m : ℝ) + 1) / 2) /
          Gamma (((m : ℝ) + (1 + 1 / (m : ℝ)) + 1) / 2) = d * K := by
    rw [h1, h2, h3]
    change _ = d * (π ^ ((d - 1) / 2) * Gamma ((2 * d - 1) / (2 * d - 2)) / (d * Gamma (d ^ 2 / (2 * d - 2))))
    field_simp [hd0.ne', hG.ne']
  have h5 : R * K = K ^ (1 - 1 / d) * V ^ (1 / d) := by
    dsimp only [R]
    rw [mul_right_comm]
    calc
      _ = (K ^ (-(1 / d)) * K ^ (1 : ℝ)) * V ^ (1 / d) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hK, show -(1 / d) + 1 = 1 - 1 / d by ring]
  change (1 / (d * C)) * (∫ x : Space (m+1), S.indicator (fun y => y i / ‖y‖ ^ (m+1)) x) =
    K ^ (1 - 1 / d) * V ^ (1 / d) / C
  rw [hS, dropIntegral hm i hR, h4, ← h5]
  field_simp [hd0.ne', hC.ne']
  <;> ring
