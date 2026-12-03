import OMAStatements.S_mo_253068

namespace OMA.X_mo_253068
open OMA.S_mo_253068 MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

noncomputable def densityConstant : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
noncomputable def scale : ℝ := 1 + 8 * densityConstant
noncomputable def gauss : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure gauss := by unfold gauss; infer_instance

lemma densityConstant_pos : 0 < densityConstant := by
  have := Real.pi_pos
  unfold densityConstant
  positivity

lemma scale_ge_one : 1 ≤ scale := by
  unfold scale
  linarith [densityConstant_pos]

lemma scale_pos : 0 < scale := zero_lt_one.trans_le scale_ge_one

lemma pdf_formula (x : ℝ) :
    gaussianPDFReal 0 1 x = densityConstant * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal, densityConstant]

lemma gauss_real (s : Set ℝ) :
    gauss.real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gauss, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

lemma gauss_right_tail (h : ℝ) (hh : 0 < h) :
    gauss.real (Ioi h) ≤ densityConstant * (Real.exp (-(h ^ 2) / 2) / h) := by
  let c := densityConstant * Real.exp (h ^ 2 / 2)
  have hc : IntegrableOn (fun x => c * Real.exp (-h * x)) (Ioi h) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hh) h).const_mul c
  rw [gauss_real]
  calc
    _ ≤ ∫ x in Ioi h, c * Real.exp (-h * x) := by
      refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hc
        measurableSet_Ioi fun x hx => ?_
      rw [pdf_formula]
      dsimp [c]
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ densityConstant_pos.le
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (x - h)]
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hh), neg_div_neg_eq]
      dsimp [c]
      rw [show densityConstant * Real.exp (h ^ 2 / 2) * (Real.exp (-h * h) / h) =
        densityConstant * ((Real.exp (h ^ 2 / 2) * Real.exp (-h * h)) / h) by ring, ← Real.exp_add]
      congr 2
      ring

lemma gauss_left_tail (h : ℝ) :
    gauss.real (Iio (-h)) = gauss.real (Ioi h) := by
  have hm : gauss.map (fun x : ℝ => -x) = gauss := by
    simp [gauss, gaussianReal_map_neg]
  rw [show gauss.real (Iio (-h)) = (gauss.map (fun x : ℝ => -x)).real (Iio (-h)) from
    congrArg (fun μ : Measure ℝ => μ.real (Iio (-h))) hm.symm]
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iio, ← measureReal_def]
  congr 1
  ext x
  change -x < -h ↔ h < x
  exact neg_lt_neg_iff

noncomputable def bandConstant (δ : ℝ) : ℝ :=
  densityConstant * Real.exp (-2) * δ / scale

lemma bandConstant_pos {δ : ℝ} (hδ : 0 < δ) : 0 < bandConstant δ := by
  unfold bandConstant
  positivity [densityConstant_pos, scale_pos]

lemma gaussian_band (h δ : ℝ) (hh : 1 ≤ h) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    densityConstant * Real.exp (-2) * Real.exp (-(h ^ 2) / 2) * (δ / h) ≤
      gauss.real (Ioc h (h + δ / h)) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  let c := densityConstant * Real.exp (-2) * Real.exp (-(h ^ 2) / 2)
  have hwidth : 0 ≤ δ / h := div_nonneg hδ.le hh0.le
  have hc : IntegrableOn (fun _ : ℝ => c) (Ioc h (h + δ / h)) := by
    refine integrableOn_const ?_ (hC := by finiteness)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  rw [gauss_real]
  calc
    _ = ∫ _ : ℝ in Ioc h (h + δ / h), c := by
      rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc]
      rw [add_sub_cancel_left, ENNReal.toReal_ofReal hwidth, mul_comm]
    _ ≤ _ := by
      refine setIntegral_mono_on hc (integrable_gaussianPDFReal 0 1).integrableOn
        measurableSet_Ioc fun x hx => ?_
      rw [pdf_formula]
      dsimp [c]
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ densityConstant_pos.le
      apply Real.exp_le_exp.mpr
      have hx₀ : 0 ≤ x := hh0.le.trans hx.1.le
      have hbound := pow_le_pow_left₀ hx₀ hx.2 2
      have hδh : δ / h ≤ 1 := (div_le_one hh0).2 (hδ₁.trans hh)
      have hsq := pow_le_pow_left₀ hwidth hδh 2
      have he : h * (δ / h) = δ := mul_div_cancel₀ δ hh0.ne'
      nlinarith only [hbound, hsq, he, hδ₁]

lemma threshold (n : ℕ) (hn : Real.exp (1 / 2 : ℝ) ≤ n) :
    ∃ h : ℝ, 1 ≤ h ∧ h * Real.exp (h ^ 2 / 2) = scale * n ∧ Real.log n ≤ h ^ 2 := by
  let f := fun h : ℝ => h * Real.exp (h ^ 2 / 2)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hn0 : 0 < (n : ℝ) := (Real.exp_pos _).trans_le hn
  have hn1 : 1 ≤ (n : ℝ) := (Real.one_le_exp (by norm_num)).trans hn
  have hs : (n : ℝ) ≤ scale * n := by
    simpa using mul_le_mul_of_nonneg_right scale_ge_one hn0.le
  have hu : 1 ≤ scale * n := hn1.trans hs
  have hbelow : f 1 ≤ scale * n := by
    simp only [f, one_pow, one_mul]
    exact hn.trans hs
  have habove : scale * n ≤ f (scale * n) := by
    dsimp [f]
    exact le_mul_of_one_le_right (mul_nonneg scale_pos.le hn0.le)
      (Real.one_le_exp (by positivity))
  obtain ⟨h, hh, hval⟩ := intermediate_value_Icc hu hf.continuousOn
    (show scale * n ∈ Icc (f 1) (f (scale * n)) from ⟨hbelow, habove⟩)
  have hh0 : 0 < h := zero_lt_one.trans_le hh.1
  have hlog : Real.log h + h ^ 2 / 2 = Real.log scale + Real.log n := by
    have he := congrArg Real.log hval
    dsimp [f] at he
    rwa [Real.log_mul hh0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_mul scale_pos.ne' hn0.ne'] at he
  refine ⟨h, hh.1, hval, ?_⟩
  have hlog' := Real.log_le_sub_one_of_pos hh0
  have hslog := Real.log_nonneg scale_ge_one
  nlinarith only [hlog, hlog', hslog, sq_nonneg (h - 1)]

lemma exp_ratio (n : ℕ) (h : ℝ) (_hh : 0 < h)
    (he : h * Real.exp (h ^ 2 / 2) = scale * n) :
    Real.exp (-(h ^ 2) / 2) / h = 1 / (scale * n) := by
  rw [show -(h ^ 2) / 2 = -(h ^ 2 / 2) by ring, Real.exp_neg, ← he, one_div, mul_inv]
  ring

lemma baseline (n : ℕ) (hn : 0 < n) (h : ℝ) (hh : 1 ≤ h)
    (he : h * Real.exp (h ^ 2 / 2) = scale * n) :
    1 - 1 / (4 * (n : ℝ)) ≤ gauss.real (Icc (-h) h) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := gauss_right_tail h hh0
  rw [exp_ratio n h hh0 he] at ht
  have hc : gauss.real (Icc (-h) h)ᶜ ≤ 2 * (densityConstant * (1 / (scale * n))) := by
    rw [show (Icc (-h) h)ᶜ = Iio (-h) ∪ Ioi h by
      ext x
      simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]]
    have hu := measureReal_union_le (μ := gauss) (Iio (-h)) (Ioi h)
    rw [gauss_left_tail h] at hu
    linarith
  rw [measureReal_compl measurableSet_Icc, probReal_univ] at hc
  have hnum : 2 * (densityConstant * (1 / (scale * n))) ≤ 1 / (4 * (n : ℝ)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hn0)).2
    have he' : 2 * (densityConstant * (1 / (scale * n))) * (4 * (n : ℝ)) =
        (8 * densityConstant) / scale := by
      field_simp [scale_pos.ne', hn0.ne']
      <;> ring
    rw [he', div_le_one scale_pos]
    unfold scale
    linarith
  linarith

lemma band_lower (n : ℕ) (h δ : ℝ) (hh : 1 ≤ h)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (he : h * Real.exp (h ^ 2 / 2) = scale * n) :
    bandConstant δ / n ≤ gauss.real (Ioc h (h + δ / h)) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hb := gaussian_band h δ hh hδ hδ₁
  calc
    _ = densityConstant * Real.exp (-2) * δ * (Real.exp (-(h ^ 2) / 2) / h) := by
      rw [exp_ratio n h hh0 he, bandConstant]
      ring
    _ ≤ _ := by
      convert hb using 1
      ring

end OMA.X_mo_253068

namespace OMA.X_mo_253068
open OMA.S_mo_253068 MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology Function

noncomputable def samples (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gauss

instance (n : ℕ) : IsProbabilityMeasure (samples n) := by unfold samples; infer_instance

def leftIndex {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨i, by omega⟩
def rightIndex {m : ℕ} (i : Fin m) : Fin (2 * m) := ⟨m + i, by omega⟩

lemma leftIndex_inj {m : ℕ} : Function.Injective (@leftIndex m) := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin (2 * m) => (k : ℕ)) h

lemma rightIndex_inj {m : ℕ} : Function.Injective (@rightIndex m) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change m + (i : ℕ) = m + (j : ℕ) at he
  omega

lemma left_lt_right {m : ℕ} (i j : Fin m) : leftIndex i < rightIndex j := by
  change (i : ℕ) < m + (j : ℕ)
  omega

def picked {m : ℕ} (p : Fin m × Fin m) : Finset (Fin (2 * m)) :=
  {leftIndex p.1, rightIndex p.2}

lemma picked_card {m : ℕ} (p : Fin m × Fin m) : (picked p).card = 2 := by
  simp [picked, (left_lt_right p.1 p.2).ne]

lemma picked_inj {m : ℕ} : Function.Injective (@picked m) := by
  intro p q h
  have hl : leftIndex p.1 ∈ picked q := h ▸ (by simp [picked] : leftIndex p.1 ∈ picked p)
  have hr : rightIndex p.2 ∈ picked q := h ▸ (by simp [picked] : rightIndex p.2 ∈ picked p)
  simp only [picked, Finset.mem_insert, Finset.mem_singleton] at hl hr
  obtain hl | hh := hl
  · obtain hh | hr := hr
    · exact ((left_lt_right q.1 p.2).ne hh.symm).elim
    · exact Prod.ext (leftIndex_inj hl) (rightIndex_inj hr)
  · exact ((left_lt_right p.1 q.2).ne hh).elim

noncomputable def cell {m : ℕ} (h δ : ℝ) (p : Fin m × Fin m) : Set (Fin (2 * m) → ℝ) :=
  Set.pi univ ((picked p).piecewise (fun _ => Ioc h (h + δ / h)) (fun _ => Icc (-h) h))

lemma cell_measurable {m : ℕ} (h δ : ℝ) (p : Fin m × Fin m) : MeasurableSet (cell h δ p) := by
  refine MeasurableSet.univ_pi (fun i => ?_)
  unfold Finset.piecewise
  split <;> first | exact measurableSet_Ioc | exact measurableSet_Icc

lemma cell_peak {m : ℕ} {h δ : ℝ} {p : Fin m × Fin m} {x : Fin (2 * m) → ℝ}
    (hx : x ∈ cell h δ p) (i : Fin (2 * m)) (hi : i ∈ picked p) : x i ∈ Ioc h (h + δ / h) := by
  have hv := hx i (mem_univ i)
  simpa [Finset.piecewise, hi] using hv

lemma cell_base {m : ℕ} {h δ : ℝ} {p : Fin m × Fin m} {x : Fin (2 * m) → ℝ}
    (hx : x ∈ cell h δ p) (i : Fin (2 * m)) (hi : i ∉ picked p) : x i ∈ Icc (-h) h := by
  have hv := hx i (mem_univ i)
  simpa [Finset.piecewise, hi] using hv

lemma cell_picked {m : ℕ} {h δ : ℝ} {p : Fin m × Fin m} {x : Fin (2 * m) → ℝ}
    (hx : x ∈ cell h δ p) (i : Fin (2 * m)) : i ∈ picked p ↔ h < x i := by
  exact ⟨fun hi => (cell_peak hx i hi).1, fun hi => by
    by_contra hnp
    exact hi.not_ge (cell_base hx i hnp).2⟩

lemma cell_disjoint {m : ℕ} (h δ : ℝ) :
    Pairwise (Disjoint on (@cell m h δ)) := by
  intro p q hpq
  refine Set.disjoint_left.mpr fun x hx hy => hpq (picked_inj ?_)
  exact Finset.ext fun i => (cell_picked hx i).trans (cell_picked hy i).symm

lemma cell_prob {m : ℕ} (h δ : ℝ) (p : Fin m × Fin m) :
    (samples (2 * m)).real (cell h δ p) =
      (gauss.real (Ioc h (h + δ / h))) ^ 2 * (gauss.real (Icc (-h) h)) ^ (2 * m - 2) := by
  rw [measureReal_def, samples, cell, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def]
  have he (i : Fin (2 * m)) :
      gauss.real ((picked p).piecewise (fun _ => Ioc h (h + δ / h)) (fun _ => Icc (-h) h) i) =
        (picked p).piecewise (fun _ => gauss.real (Ioc h (h + δ / h)))
          (fun _ => gauss.real (Icc (-h) h)) i := by
    unfold Finset.piecewise
    split <;> rfl
  simp_rw [he]
  rw [Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, Finset.prod_const, picked_card,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), picked_card, Finset.card_univ, Fintype.card_fin]

lemma baseline_power {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : 1 - 1 / (4 * (n : ℝ)) ≤ q) : 1 / 2 ≤ q ^ (n - 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
  have hb := one_add_mul_sub_le_pow (show -1 ≤ q by linarith) (n - 2)
  have hle : ((n - 2 : ℕ) : ℝ) * (1 - q) ≤ 1 / 4 := by
    calc
      _ ≤ ((n - 2 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = 1 / 4 := by field_simp [hn0.ne']
  linarith

lemma union_prob_lower (m : ℕ) (hm : 0 < m) (h δ : ℝ) (hh : 1 ≤ h)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (he : h * Real.exp (h ^ 2 / 2) = scale * ((2 * m : ℕ) : ℝ)) :
    (bandConstant δ) ^ 2 / 8 ≤ (samples (2 * m)).real (⋃ p : Fin m × Fin m, cell h δ p) := by
  have hn : 0 < 2 * m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast hn
  have hB := band_lower (2 * m) h δ hh hδ hδ₁ he
  have hQ := baseline_power hn measureReal_nonneg (baseline (2 * m) hn h hh he)
  have hc (p : Fin m × Fin m) :
      ((bandConstant δ) / ((2 * m : ℕ) : ℝ)) ^ 2 * (1 / 2) ≤ (samples (2 * m)).real (cell h δ p) := by
    rw [cell_prob]
    have hC0 := (bandConstant_pos hδ).le
    exact mul_le_mul (pow_le_pow_left₀ (div_nonneg hC0 hn0.le) hB 2) hQ
      (by norm_num) (sq_nonneg _)
  rw [measureReal_iUnion_fintype (cell_disjoint h δ) (cell_measurable h δ)]
  calc
    _ = ∑ _p : Fin m × Fin m, ((bandConstant δ) / ((2 * m : ℕ) : ℝ)) ^ 2 * (1 / 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hm0.ne']
      <;> ring
    _ ≤ _ := Finset.sum_le_sum fun p _ => hc p

lemma cell_gap {m : ℕ} (hm : 0 < m) (h δ : ℝ) (hh : 1 ≤ h) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlog : Real.log ((2 * m : ℕ) : ℝ) ≤ h ^ 2)
    (p : Fin m × Fin m) {x : Fin (2 * m) → ℝ} (hx : x ∈ cell h δ p) :
    Real.log ((2 * m : ℕ) : ℝ) * (largest x / secondLargest x - 1) ≤ 3 * δ := by
  have hp : 0 < h := zero_lt_one.trans_le hh
  have hwidth : 0 ≤ δ / h := div_nonneg hδ.le hp.le
  have hsq : h ^ 2 ≤ secondLargest x := by
    unfold secondLargest
    apply (Finset.le_fold_max _).mpr
    refine Or.inr ⟨(leftIndex p.1, rightIndex p.2), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_lt_right p.1 p.2⟩
    · apply le_min
      · exact pow_le_pow_left₀ hp.le (cell_peak hx _ (by simp [picked])).1.le 2
      · exact pow_le_pow_left₀ hp.le (cell_peak hx _ (by simp [picked])).1.le 2
  have hmax : largest x ≤ (h + δ / h) ^ 2 := by
    unfold largest
    apply (Finset.fold_max_le _).mpr
    refine ⟨sq_nonneg _, fun i _ => ?_⟩
    by_cases hi : i ∈ picked p
    · have hv := cell_peak hx i hi
      exact pow_le_pow_left₀ (hp.le.trans hv.1.le) hv.2 2
    · have hv := cell_base hx i hi
      exact sq_le_sq' (by linarith [hv.1]) (by linarith [hv.2])
  have hspos : 0 < secondLargest x := (sq_pos_of_pos hp).trans_le hsq
  have hdiv : largest x / secondLargest x ≤ (h + δ / h) ^ 2 / h ^ 2 :=
    (div_le_div_of_nonneg_right hmax hspos.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hp) hsq)
  have hsqδ : (δ / h) ^ 2 ≤ δ := by
    have hδh : δ / h ≤ δ := div_le_self hδ.le hh
    calc
      _ ≤ δ ^ 2 := pow_le_pow_left₀ hwidth hδh 2
      _ = δ * δ := by ring
      _ ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_right hδ₁ hδ.le]
  have he : h * (δ / h) = δ := mul_div_cancel₀ δ hp.ne'
  have hgap : largest x / secondLargest x - 1 ≤ (3 * δ) / h ^ 2 := by
    refine (sub_le_sub_right hdiv _).trans ?_
    rw [div_sub_one (sq_pos_of_pos hp).ne']
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [hsqδ, he]
  have hl : 0 ≤ Real.log ((2 * m : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * m by omega))
  calc
    _ ≤ Real.log ((2 * m : ℕ) : ℝ) * ((3 * δ) / h ^ 2) := mul_le_mul_of_nonneg_left hgap hl
    _ ≤ h ^ 2 * ((3 * δ) / h ^ 2) := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = 3 * δ := by field_simp [hp.ne']

lemma comparison_upper {a b : ℝ} (ha : 0 < a) (m : ℕ) (hm : 0 < m)
    (hn : Real.exp (1 / 2 : ℝ) ≤ ((2 * m : ℕ) : ℝ)) :
    comparisonProbability a b (2 * m) ≤ 1 - (bandConstant (min 1 (a / 4))) ^ 2 / 8 := by
  let δ := min 1 (a / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδa : 3 * δ < a := by
    have hδa' : δ ≤ a / 4 := min_le_right _ _
    linarith
  obtain ⟨h, hh, he, hlog⟩ := threshold (2 * m) hn
  let B := ⋃ p : Fin m × Fin m, cell h δ p
  have hB : MeasurableSet B := MeasurableSet.iUnion (cell_measurable h δ)
  have hsub : {x : Fin (2 * m) → ℝ |
      a ≤ Real.log ((2 * m : ℕ) : ℝ) * (largest x / secondLargest x - 1) ∧
        Real.log ((2 * m : ℕ) : ℝ) * (largest x / secondLargest x - 1) ≤ b} ⊆ Bᶜ := by
    intro x hx hbx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hbx
    exact ((cell_gap hm h δ hh hδ hδ₁ hlog p hp).trans_lt hδa).not_ge hx.1
  unfold comparisonProbability
  change (samples (2 * m)).real _ ≤ _
  refine (measureReal_mono hsub).trans ?_
  rw [measureReal_compl hB, probReal_univ]
  exact sub_le_sub_left (union_prob_lower m hm h δ hh hδ hδ₁ he) _

end OMA.X_mo_253068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253068.main) := by
  open OMA.S_mo_253068 OMA.X_mo_253068 Filter in
  rintro ⟨a, b, ha, _, hlim⟩
  let c := bandConstant (min 1 (a / 4)) ^ 2 / 8
  have hc : 0 < c := by
    dsimp [c]
    have h := bandConstant_pos (lt_min (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < a / 4))
    positivity
  have he := hlim.eventually (lt_mem_nhds (show 1 - c < (1 : ℝ) by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (1 / 2 : ℝ))
  let m := max M (N + 1)
  have hm : 0 < m := by dsimp [m]; omega
  have hN' : N ≤ 2 * m := by dsimp [m]; omega
  have hbound : Real.exp (1 / 2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := hM.le.trans
    (by exact_mod_cast (show M ≤ 2 * m by dsimp [m]; omega))
  exact ((hN _ hN').not_ge (comparison_upper ha m hm hbound))
