import OMAStatements.S_mo_332393

/-!
Complex Gaussian outer-product expectations.
Problem source: https://mathoverflow.net/questions/332393
Credit: @romechenko
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GaussianOuterProduct

open OMA.S_mo_332393 (standardCN vectorCN entry)

private noncomputable def radial (z : ℂ) : ℝ := ‖z‖ ^ 2

private theorem radial_measurable : Measurable radial := by
  unfold radial
  fun_prop

set_option maxHeartbeats 1600000 in
/-- The squared radius has exponential density on the positive ray. -/
private theorem lintegral_radial (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f (radial z) ∂standardCN =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) * f s := by
  rw [standardCN, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (g := fun z => f (radial z)) (hf.comp radial_measurable), ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target]
  simp only [Pi.mul_apply]
  let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-s)) * f s
  have hg : Measurable g := by unfold g; fun_prop
  have polar :
      (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 •
          (ENNReal.ofReal (Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2) / Real.pi) *
            f (radial (Complex.polarCoord.symm p)))) =
      (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (ENNReal.ofReal (p.1 / Real.pi) * g (p.1 ^ 2)) * 1) := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp₀ : 0 < p.1 := hp.1
    rw [radial, Complex.norm_polarCoord_symm, abs_of_pos hp₀]
    simp only [smul_eq_mul, mul_one, g]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hp₀.le,
      ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hp₀.le Real.pi_pos.le)]
    congr 2
    ring
  rw [polar, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hG : Measurable (fun x : ℝ => ENNReal.ofReal (x / Real.pi) * g (x ^ 2)) :=
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (x / Real.pi))).mul
      (hg.comp (by fun_prop))
  rw [lintegral_prod_mul (f := fun x => ENNReal.ofReal (x / Real.pi) * g (x ^ 2))
    (g := fun _ : ℝ => (1 : ℝ≥0∞)) hG.aemeasurable measurable_const.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, Real.volume_Ioo]
  rw [sub_neg_eq_add, ← two_mul, mul_comm,
    ← lintegral_const_mul _ hG]
  have sq_image : (fun x : ℝ => x ^ 2) '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (show 0 < x ^ 2 from pow_pos (show 0 < x from hx) 2)
    · intro hs
      exact ⟨Real.sqrt s, Real.sqrt_pos.2 hs, Real.sq_sqrt hs.le⟩
  have hChange : (∫⁻ s in Ioi (0 : ℝ), g s) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal |2 * x| * g (x ^ 2) := by
    have hDeriv (x : ℝ) : HasDerivWithinAt (fun y : ℝ => y ^ 2) (2 * x) (Ioi 0) x := by
      simpa using ((hasDerivAt_pow 2 x).hasDerivWithinAt :
        HasDerivWithinAt (fun y : ℝ => y ^ 2) ((2 : ℕ) * x ^ (2 - 1)) (Ioi 0) x)
    have hInj : InjOn (fun x : ℝ => x ^ 2) (Ioi 0) := by
      intro x hx y hy hxy
      have h := (sq_eq_sq_iff_abs_eq_abs x y).1 hxy
      rwa [abs_of_pos (show 0 < x from hx), abs_of_pos (show 0 < y from hy)] at h
    calc
      _ = ∫⁻ s in (fun x : ℝ => x ^ 2) '' Ioi 0, g s := by rw [sq_image]
      _ = _ := lintegral_image_eq_lintegral_abs_deriv_mul
        measurableSet_Ioi (fun x _ => hDeriv x) hInj g
  change _ = ∫⁻ s in Ioi (0 : ℝ), g s
  rw [hChange]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx₀ : 0 < x := hx
  rw [abs_of_pos (mul_pos two_pos hx₀), ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg two_pos.le Real.pi_pos.le)]
  congr 2
  field_simp

private noncomputable def expLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun s => ENNReal.ofReal (Real.exp (-s)))

private theorem radial_preserving : MeasurePreserving radial standardCN expLaw := by
  refine ⟨radial_measurable, ?_⟩
  apply Measure.ext
  intro A hA
  let f : ℝ → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  calc
    _ = ∫⁻ s, f s ∂standardCN.map radial := (lintegral_indicator_one hA).symm
    _ = ∫⁻ z, f (radial z) ∂standardCN := lintegral_map hf radial_measurable
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) * f s := lintegral_radial f hf
    _ = ∫⁻ s, f s ∂expLaw := (lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf).symm
    _ = expLaw A := lintegral_indicator_one hA

private theorem expLaw_integrable (f : ℝ → ℝ) :
    Integrable f expLaw ↔ IntegrableOn (fun s => Real.exp (-s) * f s) (Ioi 0) := by
  simpa only [expLaw, IntegrableOn, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    (integrable_withDensity_iff_integrable_smul₀'
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) (g := f)
      (show AEMeasurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) _ from
        (by fun_prop : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-s)))).aemeasurable)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top))

set_option maxHeartbeats 1600000 in
private theorem radial_integral (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ z, f (radial z) ∂standardCN =
      ∫ s in Ioi (0 : ℝ), Real.exp (-s) * f s := by
  calc
    _ = ∫ s, f s ∂expLaw := by
      rw [← radial_preserving.map_eq, integral_map radial_measurable.aemeasurable
        hf.aestronglyMeasurable]
    _ = _ := by
      rw [expLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private instance gaussianProbability : IsProbabilityMeasure standardCN where
  measure_univ := by
    rw [← lintegral_one, lintegral_radial (fun _ => 1) measurable_const]
    simp only [mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

private instance vectorProbability (n : ℕ) : IsProbabilityMeasure (vectorCN n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => standardCN)))

private theorem scalarExp (a : ℝ) (ha : 0 ≤ a) :
    ∫ z, Real.exp (-a * radial z) ∂standardCN = (1 + a)⁻¹ := by
  rw [radial_integral (fun s => Real.exp (-a * s)) (by fun_prop)]
  simp_rw [← Real.exp_add, show ∀ x : ℝ, -x + -a * x = -(1 + a) * x by
    intro x; ring]
  rw [integral_exp_mul_Ioi (by linarith : -(1 + a) < 0) 0]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

private theorem scalarMomentExp (a : ℝ) (ha : 0 ≤ a) :
    ∫ z, radial z * Real.exp (-a * radial z) ∂standardCN = ((1 + a)⁻¹) ^ 2 := by
  rw [radial_integral (fun s => s * Real.exp (-a * s)) (by fun_prop)]
  have hb : 0 < 1 + a := by linarith
  calc
    _ = ∫ s in Ioi (0 : ℝ), s ^ (2 - 1 : ℝ) * Real.exp (-((1 + a) * s)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one,
        mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hb,
        Real.rpow_two, Real.Gamma_two, mul_one, one_div]

set_option maxHeartbeats 1600000 in
private theorem radial_integrable : Integrable radial standardCN := by
  have h : Integrable (fun s : ℝ => s) expLaw := (expLaw_integrable _).2 (by
    have H := integrableOn_rpow_mul_exp_neg_rpow (s := 1) (p := 1)
      (by norm_num) (by norm_num)
    simpa only [Real.rpow_one, mul_comm] using H)
  exact radial_preserving.integrable_comp_of_integrable h

private theorem radialAt_integrable {n : ℕ} (i : Fin n) :
    Integrable (fun z => radial (z i)) (vectorCN n) :=
  (measurePreserving_eval (fun _ : Fin n => standardCN) i).integrable_comp_of_integrable
    radial_integrable

private theorem coe_radial_star (z : ℂ) : (radial z : ℂ) = z * star z := by
  rw [radial, Complex.sq_norm]
  exact (Complex.mul_conj z).symm

set_option maxHeartbeats 1600000 in
private theorem neg_preserving : MeasurePreserving (fun z : ℂ => -z) standardCN standardCN := by
  have h := Measure.measurePreserving_neg (volume : Measure ℂ)
  refine ⟨h.measurable, ?_⟩
  apply Measure.ext
  intro A hA
  let f := A.indicator (fun _ : ℂ => (1 : ℝ≥0∞))
  let d := fun z : ℂ => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)
  have hf : Measurable f := measurable_const.indicator hA
  have hd : Measurable d := by unfold d; fun_prop
  calc
    _ = ∫⁻ z, f z ∂standardCN.map Neg.neg := (lintegral_indicator_one hA).symm
    _ = ∫⁻ z, f (-z) ∂standardCN := lintegral_map hf h.measurable
    _ = ∫⁻ z, d z * f (-z) := lintegral_withDensity_eq_lintegral_mul _ hd
      (g := fun z => f (-z)) (hf.comp h.measurable)
    _ = ∫⁻ z, d (-z) * f (-z) := by simp [d]
    _ = ∫⁻ z, d z * f z := h.lintegral_comp (hd.mul hf)
    _ = ∫⁻ z, f z ∂standardCN := (lintegral_withDensity_eq_lintegral_mul _ hd hf).symm
    _ = standardCN A := lintegral_indicator_one hA

private def flip {n : ℕ} (i : Fin n) (z : Fin n → ℂ) (k : Fin n) : ℂ :=
  if k = i then -z k else z k

private theorem flip_preserving {n : ℕ} (i : Fin n) :
    MeasurePreserving (flip i) (vectorCN n) (vectorCN n) := by
  exact measurePreserving_pi (fun _ : Fin n => standardCN) (fun _ : Fin n => standardCN)
    (f := fun k z => if k = i then -z else z) (fun k => by
      by_cases hk : k = i
      · simpa only [if_pos hk] using neg_preserving
      · rw [show (fun z : ℂ => if k = i then -z else z) = id from
          funext fun z => if_neg hk]
        exact MeasurePreserving.id standardCN)

private noncomputable def weight {n : ℕ} (lam : Fin n → ℝ) (z : Fin n → ℂ) : ℝ :=
  ∑ k, lam k * radial (z k)

private theorem weight_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (z : Fin n → ℂ) : 0 ≤ weight lam z :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hlam k) (sq_nonneg ‖z k‖)

private theorem weight_measurable {n : ℕ} (lam : Fin n → ℝ) : Measurable (weight lam) := by
  unfold weight radial
  fun_prop

private theorem entry_diagonal {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n)
    (z : Fin n → ℂ) :
    entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j z =
      z i * star (z j) / ((1 + weight lam z : ℝ) : ℂ) := by
  unfold entry weight
  push_cast
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  have h : (∑ l, Matrix.diagonal (fun k => (lam k : ℂ)) k l * z l) =
      (lam k : ℂ) * z k := by
    simp [Matrix.diagonal_apply, ite_mul, Finset.sum_ite_eq]
  rw [h, coe_radial_star]
  ring

private theorem diagonal_entry_measurable {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) :
    Measurable (fun z : Fin n → ℂ => z i * star (z j) / ((1 + weight lam z : ℝ) : ℂ)) := by
  exact ((measurable_pi_apply i).mul
    (Complex.continuous_conj.measurable.comp (measurable_pi_apply j))).div
    (Complex.continuous_ofReal.measurable.comp (measurable_const.add (weight_measurable lam)))

private theorem positive_entry_integrable {n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (i j : Fin n) :
    Integrable (entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j) (vectorCN n) := by
  rw [show entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j =
    (fun z => z i * star (z j) / ((1 + weight lam z : ℝ) : ℂ)) from
      funext (entry_diagonal lam i j)]
  refine (((radialAt_integrable i).add (radialAt_integrable j)).div_const 2).mono'
    (diagonal_entry_measurable lam i j).aestronglyMeasurable ?_
  filter_upwards with z
  have hw : 1 ≤ 1 + weight lam z := by linarith [weight_nonneg hlam z]
  have hn : 0 ≤ ‖z i‖ * ‖z j‖ := by positivity
  rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 1 + weight lam z)]
  exact (div_le_self hn hw).trans (by
    change ‖z i‖ * ‖z j‖ ≤ (‖z i‖ ^ 2 + ‖z j‖ ^ 2) / 2
    nlinarith [sq_nonneg (‖z i‖ - ‖z j‖)])

set_option maxHeartbeats 1600000 in
private theorem offDiagonal {n : ℕ} (lam : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    (∫ z, entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j z ∂vectorCN n) = 0 := by
  let e := entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j
  change (∫ z, e z ∂vectorCN n) = 0
  have he : Measurable e := by
    change Measurable (entry (Matrix.diagonal (fun k => (lam k : ℂ))) i j)
    rw [funext (entry_diagonal lam i j)]
    exact diagonal_entry_measurable lam i j
  have hneg (z : Fin n → ℂ) : e (flip i z) = -e z := by
    have hW : weight lam (flip i z) = weight lam z := by
      unfold weight
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i <;> simp [radial, flip, hk]
    simp [e, entry_diagonal, flip, Ne.symm hij, hW, neg_div]
  have h := flip_preserving i
  have heq : (∫ z, e z ∂vectorCN n) = ∫ z, e (flip i z) ∂vectorCN n := by
    calc
      _ = ∫ z, e z ∂Measure.map (flip i) (vectorCN n) := by rw [h.map_eq]
      _ = _ := integral_map h.measurable.aemeasurable he.aestronglyMeasurable
  simp_rw [hneg, integral_neg] at heq
  linear_combination (1 / 2 : ℂ) * heq

private theorem pole_not_integrable :
    ¬ Integrable (fun s : ℝ => s / (1 - s)) expLaw := by
  intro h
  have h₁ := ((expLaw_integrable _).1 h).mono_set
    (show Ioo (1 : ℝ) 2 ⊆ Ioi 0 from fun _ hx => zero_lt_one.trans hx.1)
  have h₂ : IntegrableOn (fun s : ℝ => (s - 1)⁻¹) (Ioo 1 2) := by
    refine (h₁.norm.const_mul (Real.exp 2)).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hpos : 0 < s - 1 := sub_pos.2 hs.1
    have hexp : 1 ≤ Real.exp 2 * Real.exp (-s) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [hs.2])
    have hbase : 1 ≤ Real.exp 2 * Real.exp (-s) * s :=
      one_le_mul_of_one_le_of_one_le hexp hs.1.le
    have hsign : 1 - s = -(s - 1) := by ring
    simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hsign, abs_mul, abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos (zero_lt_one.trans hs.1), abs_neg]
    rw [← mul_div_assoc, ← mul_div_assoc, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by simpa only [mul_assoc] using hbase) hpos.le
  have hup : (fun x : ℝ => x + 1) '' Ioo 0 1 = Ioo 1 2 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro hx
      exact ⟨x - 1, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
  rw [← hup, integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := fun x => x + 1) (f' := fun _ => 1) measurableSet_Ioo
    (fun x _ => (hasDerivAt_id x |>.add_const 1).hasDerivWithinAt)
    (fun x _ y _ hxy => add_right_cancel hxy) (fun s => (s - 1)⁻¹)] at h₂
  have h₃ : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioo 0 1) := by
    simpa [Real.rpow_neg_one] using h₂
  exact (by norm_num : ¬ (-(1 : ℝ) < -1))
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 h₃)

set_option maxHeartbeats 1600000 in
private theorem arbitrary_fails :
    ¬ ∀ (n : ℕ) (_ : 0 < n) (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      Integrable (entry Q i j) (vectorCN n) := by
  intro h
  have hi := h 1 (by decide) (Matrix.diagonal (fun _ => (-1 : ℂ))) 0 0
  have heq (z : Fin 1 → ℂ) :
      entry (Matrix.diagonal (fun _ : Fin 1 => (-1 : ℂ))) 0 0 z =
        ((radial (z 0) / (1 - radial (z 0)) : ℝ) : ℂ) := by
    rw [show (fun _ : Fin 1 => (-1 : ℂ)) = (fun k : Fin 1 => (((fun _ : Fin 1 =>
      (-1 : ℝ)) k : ℝ) : ℂ)) by simp, entry_diagonal, ← coe_radial_star]
    push_cast
    simp [weight, sub_eq_add_neg]
  rw [funext heq] at hi
  have hr : Integrable (fun z : Fin 1 → ℂ => radial (z 0) / (1 - radial (z 0)))
      (vectorCN 1) := by
    have h' := Complex.reCLM.integrable_comp hi
    exact h'.congr (Filter.Eventually.of_forall fun z => Complex.ofReal_re _)
  have hf : Measurable (fun s : ℝ => s / (1 - s)) :=
    measurable_id.div (measurable_const.sub measurable_id)
  have hR : Integrable (fun z : ℂ => radial z / (1 - radial z)) standardCN :=
    ((measurePreserving_eval (fun _ : Fin 1 => standardCN) 0).integrable_comp
      (hf.comp radial_measurable).aestronglyMeasurable).1 hr
  exact pole_not_integrable ((radial_preserving.integrable_comp
    hf.aestronglyMeasurable).1 hR)

set_option maxHeartbeats 1600000 in
private theorem weightedLaplace {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (i : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    (∫ z, radial (z i) * Real.exp (-t * weight lam z) ∂vectorCN n) =
      (1 + t * lam i)⁻¹ * ∏ k, (1 + t * lam k)⁻¹ := by
  let mark (k : Fin n) (u : ℂ) : ℝ := if k = i then radial u else 1
  let f (k : Fin n) (u : ℂ) : ℝ := mark k u * Real.exp (-(t * lam k) * radial u)
  have hprod (z : Fin n → ℂ) :
      radial (z i) * Real.exp (-t * weight lam z) = ∏ k, f k (z k) := by
    have he : -t * weight lam z = ∑ k, -(t * lam k) * radial (z k) := by
      simp only [weight, Finset.mul_sum, neg_mul, mul_assoc]
    rw [he, Real.exp_sum]
    simp only [f, Finset.prod_mul_distrib, mark, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [hprod]
  rw [vectorCN, integral_fintype_prod_eq_prod]
  have hscalar (k : Fin n) :
      (∫ u, f k u ∂standardCN) =
        (if k = i then (1 + t * lam i)⁻¹ else 1) * (1 + t * lam k)⁻¹ := by
    by_cases hk : k = i
    · subst k
      simp only [f, mark, if_true, ← pow_two]
      exact scalarMomentExp _ (mul_nonneg ht (hlam i))
    · simp only [f, mark, if_neg hk, one_mul]
      exact scalarExp _ (mul_nonneg ht (hlam k))
  simp_rw [hscalar, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

set_option maxHeartbeats 1600000 in
private theorem diagonalIntegral {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (i : Fin n) :
    (∫ z, radial (z i) / (1 + weight lam z) ∂vectorCN n) =
      ∫ t in Ioi 0, Real.exp (-t) * ((1 + t * lam i)⁻¹ * ∏ k, (1 + t * lam k)⁻¹) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F (z : Fin n → ℂ) (t : ℝ) : ℝ :=
    radial (z i) * Real.exp (-((1 + weight lam z) * t))
  have hi : Integrable (Function.uncurry F) ((vectorCN n).prod ν) := by
    have hD : Integrable (fun p : (Fin n → ℂ) × ℝ => radial (p.1 i) * Real.exp (-p.2))
        ((vectorCN n).prod ν) :=
      (radialAt_integrable i).mul_prod (integrableOn_exp_neg_Ioi 0)
    refine hD.mono' (show Measurable (Function.uncurry F) from by
      dsimp only [F, Function.uncurry, radial, weight]
      fun_prop).aestronglyMeasurable ?_
    have ht : ∀ᵐ p : (Fin n → ℂ) × ℝ ∂(vectorCN n).prod ν, p.2 ∈ Ioi (0 : ℝ) :=
      Measure.QuasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd (μ := vectorCN n) (ν := ν))
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ht] with p hp
    have hr : 0 ≤ radial (p.1 i) := sq_nonneg _
    have hh : 0 ≤ weight lam p.1 := weight_nonneg hlam p.1
    change 0 < p.2 at hp
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ hr
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hh hp.le]
  have hp (z : Fin n → ℂ) : (∫ t, F z t ∂ν) = radial (z i) / (1 + weight lam z) := by
    have h : -(1 + weight lam z) < 0 := by linarith [weight_nonneg hlam z]
    change (∫ t, radial (z i) * Real.exp (-((1 + weight lam z) * t)) ∂ν) = _
    simp_rw [← neg_mul]
    rw [integral_const_mul]
    change radial (z i) * (∫ t in Ioi (0 : ℝ), Real.exp (-(1 + weight lam z) * t)) = _
    rw [integral_exp_mul_Ioi h 0]
    simp only [mul_zero, Real.exp_zero, div_eq_mul_inv, inv_neg, mul_neg, neg_mul, one_mul, neg_neg]
  calc
    _ = ∫ z, ∫ t, F z t ∂ν ∂vectorCN n := by simp_rw [hp]
    _ = ∫ t, ∫ z, F z t ∂vectorCN n ∂ν := integral_integral_swap hi
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hF (z : Fin n → ℂ) :
          F z t = Real.exp (-t) * (radial (z i) * Real.exp (-t * weight lam z)) := by
        dsimp only [F]
        rw [show -((1 + weight lam z) * t) = -t + -t * weight lam z by ring, Real.exp_add]
        ring
      simp_rw [hF, integral_const_mul, weightedLaplace lam hlam i t (le_of_lt ht)]

theorem result : type_of% @OMA.S_mo_332393.main := by
  refine ⟨arbitrary_fails, ?_⟩
  intro n lam hlam i j
  refine ⟨positive_entry_integrable lam hlam i j, ?_⟩
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    have heq (z : Fin n → ℂ) :
        entry (Matrix.diagonal (fun k => (lam k : ℂ))) i i z =
          ((radial (z i) / (1 + weight lam z) : ℝ) : ℂ) := by
      rw [entry_diagonal, ← coe_radial_star, Complex.ofReal_div]
    rw [funext heq]
    calc
      _ = ((∫ z, radial (z i) / (1 + weight lam z) ∂vectorCN n : ℝ) : ℂ) :=
        integral_complex_ofReal (f := fun z => radial (z i) / (1 + weight lam z))
      _ = _ := congrArg Complex.ofReal (diagonalIntegral lam hlam i)
  · rw [if_neg h]
    exact offDiagonal lam i j h

end GaussianOuterProduct

theorem OMA.solution : type_of% @OMA.S_mo_332393.main := GaussianOuterProduct.result
