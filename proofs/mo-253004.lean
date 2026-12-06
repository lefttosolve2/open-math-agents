import OMAStatements.S_mo_253004

open MeasureTheory

namespace OMA.S_mo_253004

lemma bound (p : Measure ℝ) [IsLocallyFiniteMeasure p] (φ : ℝ → ℝ) (ε : ℝ)
    (h1 : ∀ x, |φ x| ≤ ε) (h2 : ∀ x, x ∉ Metric.closedBall (0:ℝ) 1 → φ x = 0) :
    |∫ x, φ x ∂p| ≤ ε * p.real (Metric.closedBall (0:ℝ) 1) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2]
  have := norm_setIntegral_le_of_norm_le_const (μ := p) (s := Metric.closedBall (0:ℝ) 1)
    (f := φ) (C := ε) (isCompact_closedBall 0 1).measure_lt_top (fun x _ => by
      rw [Real.norm_eq_abs]; exact h1 x)
  simpa [Real.norm_eq_abs] using this

lemma key (p q : Measure ℝ) [IsLocallyFiniteMeasure p] [IsLocallyFiniteMeasure q]
    (c : ℝ) (hc : c ≠ 0) (h : ∀ φ, IsTest φ → c * deriv φ 0 = ∫ x, φ x ∂p - ∫ x, φ x ∂q) :
    False := by
  set P := p.real (Metric.closedBall (0:ℝ) 1)
  set Q := q.real (Metric.closedBall (0:ℝ) 1)
  have hP : 0 ≤ P := measureReal_nonneg
  have hQ : 0 ≤ Q := measureReal_nonneg
  set ε : ℝ := min 1 (|c| / (2 * (P + Q + 1))) with hε
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hεpos : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ |c| / (2 * (P + Q + 1)) := min_le_right _ _
  let b : ContDiffBump (0:ℝ) := ⟨ε/2, ε, by positivity, by linarith⟩
  let φ : ℝ → ℝ := fun x => x * b x
  have hφt : IsTest φ := by
    refine ⟨contDiff_id.mul b.contDiff, ?_⟩
    exact b.hasCompactSupport.mul_left
  have hd : deriv φ 0 = 1 := by
    have : φ =ᶠ[nhds 0] fun x => x := by
      filter_upwards [b.eventuallyEq_one] with x hx
      simp [φ, hx]
    rw [this.deriv_eq]; simp
  have hzero : ∀ x, x ∉ Metric.closedBall (0:ℝ) 1 → φ x = 0 := by
    intro x hx
    have : b x = 0 := by
      rw [← Function.notMem_support, b.support_eq]
      intro hb
      apply hx
      have : dist x 0 < ε := hb
      simp only [Metric.mem_closedBall]; linarith
    simp [φ, this]
  have habs : ∀ x, |φ x| ≤ ε := by
    intro x
    by_cases hx : dist x 0 < ε
    · have h0 := b.nonneg (x := x)
      have h1 := b.le_one (x := x)
      simp only [φ, abs_mul, abs_of_nonneg h0]
      have : |x| < ε := by simpa [Real.dist_eq] using hx
      calc |x| * b x ≤ ε * 1 := by
            apply mul_le_mul this.le h1 h0 hεpos.le
        _ = ε := mul_one _
    · have : b x = 0 := by
        rw [← Function.notMem_support, b.support_eq]
        exact hx
      simp [φ, this, hεpos.le]
  have e := h φ hφt
  rw [hd, mul_one] at e
  have bp := bound p φ ε habs hzero
  have bq := bound q φ ε habs hzero
  have : |c| ≤ ε * P + ε * Q := by
    rw [e]
    calc _ ≤ |∫ x, φ x ∂p| + |∫ x, φ x ∂q| := abs_sub _ _
      _ ≤ _ := add_le_add bp bq
  have h3 : ε * (P + Q + 1) ≤ |c| / 2 := by
    calc ε * (P + Q + 1) ≤ |c| / (2 * (P + Q + 1)) * (P + Q + 1) :=
          mul_le_mul_of_nonneg_right hε2 (by positivity)
      _ = |c| / 2 := by field_simp
  nlinarith

lemma int_deriv_zero (φ : ℝ → ℝ) (hφ : IsTest φ) : ∫ x, deriv φ x = 0 := by
  have h1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
  have hc : Continuous (deriv φ) := h1.continuous_deriv le_rfl
  have hi : Integrable (deriv φ) := hc.integrable_of_hasCompactSupport hφ.2.deriv
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn,
    hφ.2.integral_Iic_deriv_eq h1, hφ.2.integral_Ioi_deriv_eq h1]
  ring

lemma deriv_integrable (φ : ℝ → ℝ) (hφ : IsTest φ) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    Integrable (deriv φ) μ := by
  have h1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
  exact (h1.continuous_deriv le_rfl).integrable_of_hasCompactSupport hφ.2.deriv

noncomputable def R1 : Rep where
  n := 1
  pos := fun k => if k = 1 then Measure.dirac 0 else 0
  neg := fun _ => 0
  pos_lf := by intro k; split_ifs <;> infer_instance
  neg_lf := by intro k; infer_instance

noncomputable def R2 : Rep where
  n := 1
  pos := fun k => if k = 1 then Measure.dirac 0 + volume else 0
  neg := fun _ => 0
  pos_lf := by
    intro k; split_ifs
    · refine ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_ball_lt_top⟩
    · infer_instance
  neg_lf := by intro k; infer_instance

lemma R1_one (φ : ℝ → ℝ) :
    (-1 : ℝ) ^ 1 * pair (R1.pos 1) (R1.neg 1) (iteratedDeriv 1 φ) = - deriv φ 0 := by
  simp [R1, pair, iteratedDeriv_one]

lemma R2_one (φ : ℝ → ℝ) (hφ : IsTest φ) :
    (-1 : ℝ) ^ 1 * pair (R2.pos 1) (R2.neg 1) (iteratedDeriv 1 φ) = - deriv φ 0 := by
  simp only [R2, pair, iteratedDeriv_one, ↓reduceIte, integral_zero_measure, sub_zero]
  rw [integral_add_measure (deriv_integrable φ hφ _) (deriv_integrable φ hφ _),
    int_deriv_zero φ hφ]
  simp

lemma R1_act (φ : ℝ → ℝ) : R1.act φ = - deriv φ 0 := by
  have := R1_one φ
  simp only [Rep.act, show R1.n = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [this]
  simp [R1, pair]

lemma R2_act (φ : ℝ → ℝ) (hφ : IsTest φ) : R2.act φ = - deriv φ 0 := by
  have := R2_one φ hφ
  simp only [Rep.act, show R2.n = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [this]
  simp [R2, pair]

lemma noMeasure (p q : Measure ℝ) [IsLocallyFiniteMeasure p] [IsLocallyFiniteMeasure q]
    (h : ∀ φ, IsTest φ → - deriv φ 0 = pair p q φ) : False :=
  key p q (-1) (by norm_num) (fun φ hφ => by rw [neg_one_mul]; exact h φ hφ)

lemma minR (R : Rep) (hn : R.n = 1) (hR : ∀ φ, IsTest φ → R.act φ = - deriv φ 0) :
    MinimalOrder R := by
  intro R' h
  rw [hn]
  by_contra hlt
  have hn0 : R'.n = 0 := by omega
  haveI := R'.pos_lf 0
  haveI := R'.neg_lf 0
  exact noMeasure (R'.pos 0) (R'.neg 0) (fun φ hφ => by
    rw [← hR φ hφ, ← h φ hφ]; simp [Rep.act, hn0])

lemma sumR (R : Rep) (hn : R.n = 1)
    (hR1 : ∀ φ, IsTest φ → (-1 : ℝ) ^ 1 * pair (R.pos 1) (R.neg 1) (iteratedDeriv 1 φ)
      = - deriv φ 0) : SummandsMinimal R := by
  rintro k hk1 hkn ⟨j, p, q, hj, hp, hq, h⟩
  have hk : k = 1 := by omega
  subst hk
  have hj0 : j = 0 := by omega
  subst hj0
  exact noMeasure p q (fun φ hφ => by rw [← hR1 φ hφ, h φ hφ]; simp)

end OMA.S_mo_253004

open OMA.S_mo_253004 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro H
  have hsame : SameDist R1 R2 := fun φ hφ => by rw [R1_act, R2_act φ hφ]
  have hmin1 : MinimalOrder R1 := minR R1 rfl (fun φ _ => R1_act φ)
  have hmin2 : MinimalOrder R2 := minR R2 rfl R2_act
  have hs1 : SummandsMinimal R1 := sumR R1 rfl (fun φ _ => R1_one φ)
  have hs2 : SummandsMinimal R2 := sumR R2 rfl R2_one
  have key := H R1 R2 hmin1 hs1 hmin2 hs2 hsame 1 le_rfl
  let b : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : IsTest b := ⟨b.contDiff, b.hasCompactSupport⟩
  have e := key b hb
  have hi : ∀ μ : Measure ℝ, [IsLocallyFiniteMeasure μ] → Integrable b μ :=
    fun μ _ => b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  simp only [R1, R2, pair, ↓reduceIte, integral_zero_measure, sub_zero] at e
  rw [integral_add_measure (hi _) (hi _)] at e
  have := b.integral_pos (μ := volume)
  linarith
