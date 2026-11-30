import OMAStatements.S_mo_254059

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

private lemma homogeneous_eval_mul {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (hF : F.IsHomogeneous d) (r : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (fun i => r * x i) F = r^d * MvPolynomial.eval x F := by
  classical
  simp only [MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hF.degree_eq_sum_deg_support hm]
  ring

private lemma radial_singleton (k : ℕ) (r : Ioi (0 : ℝ)) :
    volumeIoiPow k {r} = 0 := by
  rw [volumeIoiPow, withDensity_apply _ (measurableSet_singleton r)]
  apply setLIntegral_measure_zero
  rw [comap_subtype_coe_apply measurableSet_Ioi]
  simp

private lemma radial_Iic (k : ℕ) (r : Ioi (0 : ℝ)) :
    volumeIoiPow k (Iic r) = ENNReal.ofReal (r.val^(k+1) / (k+1)) := by
  have he : Iic r \ {r} = Iio r := by ext x; simp [lt_iff_le_and_ne]
  rw [← volumeIoiPow_apply_Iio, ← he, measure_sdiff_null (radial_singleton k r)]

private lemma radial_univ (k : ℕ) : volumeIoiPow k univ = ⊤ := by
  by_contra h
  let a := (volumeIoiPow k univ).toReal
  let R : ℝ := (a+1) * ((k : ℝ)+1)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hR : 1 ≤ R := by
    dsimp [R]
    nlinarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) k)]
  let r : Ioi (0 : ℝ) := ⟨R, zero_lt_one.trans_le hR⟩
  have hh := ENNReal.toReal_mono h (measure_mono (μ := volumeIoiPow k)
    (subset_univ (Iic r)))
  rw [radial_Iic, ENNReal.toReal_ofReal (by positivity)] at hh
  have hpow := le_self_pow₀ hR (Nat.succ_ne_zero k)
  have hquot : R / ((k : ℝ)+1) ≤ r.val^(k+1) / ((k : ℝ)+1) :=
    div_le_div_of_nonneg_right hpow (by positivity)
  dsimp [R] at hquot
  rw [mul_div_cancel_right₀ _ (by positivity : (k : ℝ)+1 ≠ 0)] at hquot
  linarith

private lemma radial_fiber {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) :
    volumeIoiPow (n-1) {r : Ioi (0 : ℝ) | r.val^d * a ≤ 1} =
      ENNReal.ofReal (1 / (n : ℝ)) * ENNReal.rpow (ENNReal.ofReal a) (-(n : ℝ)/(d : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rcases ha.eq_or_lt with rfl | ha'
  · simp [radial_univ, ENNReal.zero_rpow_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hnR) hdR),
      hnR]
  · let R := a ^ (-(d : ℝ)⁻¹)
    have hR : 0 < R := Real.rpow_pos_of_pos ha' _
    let r₀ : Ioi (0 : ℝ) := ⟨R, hR⟩
    have hrpow : R^d = a⁻¹ := by
      dsimp [R]
      rw [← Real.rpow_mul_natCast ha, neg_mul, inv_mul_cancel₀ hdR.ne', Real.rpow_neg_one]
    have hset : {r : Ioi (0 : ℝ) | r.val^d * a ≤ 1} = Iic r₀ := by
      ext r
      change r.val^d * a ≤ 1 ↔ r.val ≤ R
      rw [← le_div_iff₀ ha', one_div, ← hrpow, ← Real.rpow_natCast r.val d,
        ← Real.rpow_natCast R d, Real.rpow_le_rpow_iff r.property.le hR.le hdR]
    rw [hset, radial_Iic, Nat.sub_add_cancel hn, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one, sub_add_cancel]
    change ENNReal.ofReal (R^n / (n : ℝ)) = ENNReal.ofReal (1 / (n : ℝ)) *
      (ENNReal.ofReal a) ^ (-(n : ℝ) / (d : ℝ))
    rw [ENNReal.ofReal_rpow_of_pos ha']
    have he : R ^ n = a ^ (-(n : ℝ) / (d : ℝ)) := by
      dsimp [R]
      rw [← Real.rpow_mul_natCast ha]
      congr 1
      ring
    rw [← he, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

theorem OMA.solution : type_of% @OMA.S_mo_254059.main := by
  intro n d F hn hd hF
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let value (x : E) : ℝ := |MvPolynomial.eval (fun i => x i) F|
  let μ : Measure E := volume
  have hv : Continuous value := by
    apply Continuous.abs
    exact (MvPolynomial.continuous_eval F).comp (PiLp.continuous_ofLp 2 _)
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.finrank_pos_iff.mp (hdim ▸ hn)
  let B : Set E := {x | value x ≤ 1}
  let P : Set (S × Ioi (0 : ℝ)) := {p | value (p.2.val • p.1.val) ≤ 1}
  have hP : MeasurableSet P := by
    exact measurableSet_le (hv.measurable.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))) measurable_const
  let e := homeomorphUnitSphereProd E
  have he : μ.comap (Subtype.val : ({0}ᶜ : Set E) → E) (e ⁻¹' P) =
      (μ.toSphere.prod (volumeIoiPow (n-1))) P := by
    have hm := μ.measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at hm
    exact hm.measure_preimage hP.nullMeasurableSet
  have himage : (Subtype.val : ({0}ᶜ : Set E) → E) '' (e ⁻¹' P) = B \ {0} := by
    have hval (x : ({0}ᶜ : Set E)) : (e x).2.val • (e x).1.val = x.val := by
      rw [← homeomorphUnitSphereProd_symm_apply_coe E]
      exact congrArg Subtype.val (e.symm_apply_apply x)
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change value ((e y).2.val • (e y).1.val) ≤ 1 at hy
      rw [hval] at hy
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hx₀⟩
      refine ⟨⟨x, hx₀⟩, ?_, rfl⟩
      change value ((e ⟨x, hx₀⟩).2.val • (e ⟨x, hx₀⟩).1.val) ≤ 1
      rw [hval]
      exact hx
  rw [comap_subtype_coe_apply (measurableSet_singleton (0 : E)).compl, himage,
    measure_sdiff_null (measure_singleton (0 : E)), Measure.prod_apply hP] at he
  have hfiber (s : S) : Prod.mk s ⁻¹' P =
      {r : Ioi (0 : ℝ) | r.val^d * value s.val ≤ 1} := by
    ext r
    change |MvPolynomial.eval (fun i => (r.val • s.val) i) F| ≤ 1 ↔
      r.val^d * |MvPolynomial.eval (fun i => s.val i) F| ≤ 1
    change |MvPolynomial.eval (fun i => r.val * s.val i) F| ≤ 1 ↔ _
    rw [homogeneous_eval_mul hF, abs_mul, abs_of_nonneg (pow_nonneg r.property.le _)]
  have hcalc : μ B = ENNReal.ofReal (1 / (n : ℝ)) *
      ∫⁻ s : S, ENNReal.rpow (ENNReal.ofReal (value s.val)) (-(n : ℝ)/(d : ℝ)) ∂μ.toSphere := by
    rw [he]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro s
    rw [hfiber]
    exact radial_fiber hn (by omega : 0 < d) (abs_nonneg _)
  change μ B < ⊤ ↔ _
  rw [hcalc]
  simp [lt_top_iff_ne_top, ENNReal.mul_eq_top, hn.ne', value, μ, S, E]
