import OMAStatements.S_mo_135927

namespace OMA.P_mo_135927

open OMA.S_mo_135927 MeasureTheory Set
open scoped ENNReal

private lemma exists_odd_int_close_sqrt_two (δ : ℝ) (hδ : 0 < δ) :
    ∃ k m : ℤ, |((k : ℝ) + 1 / 2) * Real.sqrt 2 - (2 * (m : ℝ) + 1)| < δ := by
  have hirr : Irrational (Real.sqrt 2 / 2) := by
    have h := irrational_sqrt_two.div_ratCast (q := 2) (by norm_num)
    simpa using h
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hdense : DenseRange (fun k : ℤ => (k • (Real.sqrt 2 / 2 : ℝ) : AddCircle (1 : ℝ))) := by
    have h := AddCircle.denseRange_zsmul_coe_iff (a := Real.sqrt 2 / 2) (p := 1)
    have hirr1 : Irrational (Real.sqrt 2 / 2 / 1) := by simpa using hirr
    simpa [zsmul_eq_mul] using h.mpr hirr1
  let target : AddCircle (1 : ℝ) := (((1 / 2 - Real.sqrt 2 / 4 : ℝ)) : AddCircle (1 : ℝ))
  have hopen : IsOpen (Metric.ball target (δ / 2)) := Metric.isOpen_ball
  have hne : (Metric.ball target (δ / 2)).Nonempty := ⟨target, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨k, hy_ball⟩ := hdense.exists_mem_open hopen hne
  rw [Metric.mem_ball, dist_eq_norm, QuotientAddGroup.norm_eq_infDist] at hy_ball
  have hcoe : (k • (Real.sqrt 2 / 2 : ℝ) : AddCircle (1 : ℝ)) - target =
      ((((k : ℝ) * (Real.sqrt 2 / 2) - (1 / 2 - Real.sqrt 2 / 4) : ℝ) : AddCircle (1 : ℝ))) := by
    simp [target, QuotientAddGroup.mk_sub]
  rw [hcoe] at hy_ball
  have hne_set : ({m : ℝ | (m : AddCircle (1 : ℝ)) =
      (((k : ℝ) * (Real.sqrt 2 / 2) - (1 / 2 - Real.sqrt 2 / 4) : ℝ) : AddCircle (1 : ℝ))}).Nonempty :=
    ⟨_, rfl⟩
  rw [Metric.infDist_lt_iff hne_set] at hy_ball
  obtain ⟨y, hy_eq, hy_dist⟩ := hy_ball
  have hy_sub : -y + ((k : ℝ) * (Real.sqrt 2 / 2) - (1 / 2 - Real.sqrt 2 / 4)) ∈
      AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq.mp hy_eq
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hy_sub
  rw [zsmul_eq_mul, mul_one] at hm
  rw [Real.dist_eq, zero_sub, abs_neg] at hy_dist
  refine ⟨k, m, ?_⟩
  have hmul : ((k : ℝ) + 1 / 2) * Real.sqrt 2 - (2 * (m : ℝ) + 1) = 2 * y := by linarith
  rw [hmul, abs_mul, abs_of_pos two_pos]
  linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro hmain
  let e : Space 1 := EuclideanSpace.single 0 1
  let a : Space 1 := (Real.sqrt 2 / 2 : ℝ) • e
  let P : Set (Space 1) := Metric.closedBall 0 1
  have hP_compact : IsCompact P := isCompact_closedBall 0 1
  have hP_convex : Convex ℝ P := convex_closedBall 0 1
  have hP_int : (interior P).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    exact ⟨1, zero_lt_one, Metric.ball_subset_closedBall⟩
  have hP_symm : ∀ x : Space 1, x ∈ P ↔ -x ∈ P := fun x => by
    simp [P, Metric.mem_closedBall]
  let q : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  let μ : Measure (Space 1) :=
    q • Measure.dirac e + q • Measure.dirac (-e) +
      q • Measure.dirac a + q • Measure.dirac (-a)
  have hq4 : q + q + q + q = 1 := by
    dsimp only [q]
    have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
    have h4top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
    calc (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹
        = 4 * (4 : ℝ≥0∞)⁻¹ := by ring
      _ = 1 := ENNReal.mul_inv_cancel h4 h4top
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp [μ, hq4]⟩
  have he_norm : ‖e‖ = 1 := by simp [e]
  have ha_norm : ‖a‖ ≤ 1 := by
    rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsq : Real.sqrt 2 < 2 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hsupp : μ Pᶜ = 0 := by
    have heP : e ∈ P := by simp [P, he_norm]
    have hneP : -e ∈ P := by simp [P, he_norm]
    have haP : a ∈ P := by simp [P, ha_norm]
    have hnaP : -a ∈ P := by simp [P, ha_norm]
    simp [μ, Set.indicator_of_notMem, heP, hneP, haP, hnaP]
  have hreflect : Measure.map (fun x : Space 1 => -x) μ = μ := by
    have hmeas : Measurable (fun x : Space 1 => -x) := measurable_neg
    dsimp only [μ]
    rw [Measure.map_add _ _ hmeas, Measure.map_add _ _ hmeas, Measure.map_add _ _ hmeas,
      Measure.map_smul, Measure.map_smul, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hmeas, Measure.map_dirac' hmeas,
      Measure.map_dirac' hmeas, Measure.map_dirac' hmeas, neg_neg, neg_neg]
    ac_rfl
  obtain ⟨ξ, hξ_min⟩ := hmain 1 P hP_compact hP_convex hP_int hP_symm μ hsupp hreflect
  -- Compute transform μ η explicitly: (cos (2π η₀) + cos (π √2 η₀)) / 2
  have htrans : ∀ η : Space 1,
      transform μ η = (Real.cos (2 * Real.pi * η 0) + Real.cos (Real.pi * Real.sqrt 2 * η 0)) / 2 := by
    intro η
    dsimp only [transform, μ]
    let g : Space 1 → ℝ := fun x => Real.cos (2 * Real.pi * inner ℝ η x)
    have hg_cont : Continuous g :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))
    have hdirac_int : ∀ x₀ : Space 1, Integrable g (q • Measure.dirac x₀) := fun x₀ =>
      (Integrable.of_bound hg_cont.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).smul_measure
        (by dsimp only [q]; exact ENNReal.inv_ne_top.mpr (by norm_num))
    rw [integral_add_measure
        (((hdirac_int e).add_measure (hdirac_int (-e))).add_measure (hdirac_int a)) (hdirac_int (-a)),
      integral_add_measure ((hdirac_int e).add_measure (hdirac_int (-e))) (hdirac_int a),
      integral_add_measure (hdirac_int e) (hdirac_int (-e))]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul, q]
    have hie : inner ℝ η e = η 0 := by
      simp [e, EuclideanSpace.inner_single_right]
    have hine : inner ℝ η (-e) = -η 0 := by rw [inner_neg_right, hie]
    have hia : inner ℝ η a = (Real.sqrt 2 / 2) * η 0 := by
      simp only [a, inner_smul_right, hie]
    have hina : inner ℝ η (-a) = -((Real.sqrt 2 / 2) * η 0) := by rw [inner_neg_right, hia]
    dsimp only [g]
    rw [hie, hine, hia, hina]
    have hc1 : Real.cos (2 * Real.pi * -η 0) = Real.cos (2 * Real.pi * η 0) := by
      rw [mul_neg, Real.cos_neg]
    have hc2 : Real.cos (2 * Real.pi * -((Real.sqrt 2 / 2) * η 0)) =
        Real.cos (Real.pi * Real.sqrt 2 * η 0) := by
      rw [mul_neg, Real.cos_neg]; congr 1; ring
    have hc3 : Real.cos (2 * Real.pi * (Real.sqrt 2 / 2 * η 0)) =
        Real.cos (Real.pi * Real.sqrt 2 * η 0) := by
      congr 1; ring
    rw [hc1, hc2, hc3]
    ring
  -- Show transform μ ξ > -1
  have hgt : -1 < transform μ ξ := by
    rw [htrans ξ]
    have hc1 : -1 ≤ Real.cos (2 * Real.pi * ξ 0) := Real.neg_one_le_cos _
    have hc2 : -1 ≤ Real.cos (Real.pi * Real.sqrt 2 * ξ 0) := Real.neg_one_le_cos _
    by_contra hle
    have heq1 : Real.cos (2 * Real.pi * ξ 0) = -1 := by linarith
    have heq2 : Real.cos (Real.pi * Real.sqrt 2 * ξ 0) = -1 := by linarith
    rw [Real.cos_eq_neg_one_iff] at heq1 heq2
    obtain ⟨k, hk⟩ := heq1
    obtain ⟨m, hm⟩ := heq2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : 2 * ξ 0 = 2 * (k : ℝ) + 1 := by
      have : 2 * Real.pi * ξ 0 = Real.pi * (2 * (k : ℝ) + 1) := by linarith
      nlinarith [Real.pi_pos]
    have h2 : Real.sqrt 2 * ξ 0 = 2 * (m : ℝ) + 1 := by
      have : Real.pi * Real.sqrt 2 * ξ 0 = Real.pi * (2 * (m : ℝ) + 1) := by linarith
      nlinarith [Real.pi_pos]
    have hk_ne : (2 * (k : ℝ) + 1) ≠ 0 := by
      intro h0
      have hk_int : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h0
      omega
    let q0 : ℚ := ((2 * m + 1) * 2 : ℚ) / (2 * k + 1 : ℚ)
    have hq : (q0 : ℝ) = Real.sqrt 2 := by
      dsimp only [q0]
      push_cast
      rw [div_eq_iff hk_ne]
      linear_combination Real.sqrt 2 * h1 - 2 * h2
    exact irrational_sqrt_two ⟨q0, hq⟩
  -- Construct η with transform μ η < transform μ ξ
  let ε : ℝ := transform μ ξ + 1
  have hε : 0 < ε := by linarith
  obtain ⟨k, m, hkm⟩ := exists_odd_int_close_sqrt_two (ε / Real.pi) (div_pos hε Real.pi_pos)
  let η : Space 1 := EuclideanSpace.single 0 ((k : ℝ) + 1 / 2)
  have hη0 : η 0 = (k : ℝ) + 1 / 2 := by simp [η]
  have hcos1 : Real.cos (2 * Real.pi * η 0) = -1 := by
    rw [hη0]
    have harg : 2 * Real.pi * ((k : ℝ) + 1 / 2) = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hcos2 : Real.cos (Real.pi * Real.sqrt 2 * η 0) < -1 + 2 * ε := by
    rw [hη0]
    set d : ℝ := ((k : ℝ) + 1 / 2) * Real.sqrt 2 - (2 * (m : ℝ) + 1)
    have harg : Real.pi * Real.sqrt 2 * ((k : ℝ) + 1 / 2) =
        (Real.pi * d + Real.pi) + (m : ℝ) * (2 * Real.pi) := by
      dsimp only [d]; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    have hlip : |Real.cos (Real.pi * d) - Real.cos 0| ≤ |Real.pi * d - 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (Real.pi * d) 0
    rw [Real.cos_zero, sub_zero, abs_mul, abs_of_pos Real.pi_pos] at hlip
    have hd_lt : Real.pi * |d| < ε := by
      have h1 : |d| * Real.pi < ε := (lt_div_iff₀ Real.pi_pos).mp hkm
      linarith
    have h1mc : 1 - Real.cos (Real.pi * d) ≤ |Real.cos (Real.pi * d) - 1| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hlt : transform μ η < transform μ ξ := by
    rw [htrans η, hcos1]
    dsimp only [ε] at hcos2
    linarith
  linarith [hξ_min η]

end OMA.P_mo_135927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) :=
  OMA.P_mo_135927.disproof
