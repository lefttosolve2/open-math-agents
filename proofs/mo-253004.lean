import OMAStatements.S_mo_253004
import Mathlib

namespace OMA.P_mo_253004

open MeasureTheory OMA.S_mo_253004

lemma lf_add (μ ν : Measure ℝ) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    IsLocallyFiniteMeasure (μ + ν) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds x
  obtain ⟨t, ht, hνt⟩ := ν.finiteAt_nhds x
  refine ⟨s ∩ t, Filter.inter_mem hs ht, ?_⟩
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (measure_mono Set.inter_subset_left) hμs,
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) hνt⟩

lemma lf_ite (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (k : ℕ) :
    IsLocallyFiniteMeasure (if k = 1 then μ else 0) := by
  split_ifs <;> infer_instance

noncomputable def R0 : Rep :=
  ⟨1, fun k => if k = 1 then Measure.dirac 0 else 0, fun _ => 0,
    fun k => lf_ite _ k, fun _ => inferInstance⟩

noncomputable def R1 : Rep :=
  ⟨1, fun k => if k = 1 then Measure.dirac 0 + volume else 0, fun _ => 0,
    fun k => by have := lf_add (Measure.dirac (0 : ℝ)) volume; exact lf_ite _ k,
    fun _ => inferInstance⟩

lemma test_deriv_cont {φ : ℝ → ℝ} (hφ : IsTest φ) : Continuous (deriv φ) :=
  hφ.1.continuous_deriv (by simp)

lemma test_deriv_int {φ : ℝ → ℝ} (hφ : IsTest φ) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    Integrable (deriv φ) μ :=
  (test_deriv_cont hφ).integrable_of_hasCompactSupport hφ.2.deriv

lemma integral_deriv_zero {φ : ℝ → ℝ} (hφ : IsTest φ) : ∫ x, deriv φ x = 0 := by
  have hd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    ((hφ.1.differentiable (by simp)) x).hasDerivAt
  exact integral_eq_zero_of_hasDerivAt_of_integrable hd (test_deriv_int hφ volume)
    (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2)

lemma term_R0 {φ : ℝ → ℝ} :
    (-1 : ℝ) ^ 1 * pair (R0.pos 1) (R0.neg 1) (iteratedDeriv 1 φ) = -(deriv φ 0) := by
  simp [R0, pair]

lemma term_R1 {φ : ℝ → ℝ} (hφ : IsTest φ) :
    (-1 : ℝ) ^ 1 * pair (R1.pos 1) (R1.neg 1) (iteratedDeriv 1 φ) = -(deriv φ 0) := by
  have h1 : ∫ x, deriv φ x ∂(Measure.dirac (0 : ℝ) + volume) = deriv φ 0 := by
    rw [integral_add_measure (test_deriv_int hφ _) (test_deriv_int hφ _), integral_dirac,
      integral_deriv_zero hφ, add_zero]
  simp [R1, pair, h1]

lemma act_R0 {φ : ℝ → ℝ} : R0.act φ = -(deriv φ 0) := by
  have h := term_R0 (φ := φ)
  have h0 : pair (R0.pos 0) (R0.neg 0) (iteratedDeriv 0 φ) = 0 := by simp [R0, pair]
  have hn : R0.n = 1 := rfl
  rw [Rep.act, hn, Finset.sum_range_succ, Finset.sum_range_one, h, h0]
  simp

lemma act_R1 {φ : ℝ → ℝ} (hφ : IsTest φ) : R1.act φ = -(deriv φ 0) := by
  have h := term_R1 hφ
  have h0 : pair (R1.pos 0) (R1.neg 0) (iteratedDeriv 0 φ) = 0 := by simp [R1, pair]
  have hn : R1.n = 1 := rfl
  rw [Rep.act, hn, Finset.sum_range_succ, Finset.sum_range_one, h, h0]
  simp

lemma core (p q : Measure ℝ) [IsLocallyFiniteMeasure p] [IsLocallyFiniteMeasure q]
    (h : ∀ φ, IsTest φ → pair p q φ = -(deriv φ 0)) : False := by
  have hP0 : 0 ≤ (p (Set.Icc (-1) 1)).toReal := ENNReal.toReal_nonneg
  have hQ0 : 0 ≤ (q (Set.Icc (-1) 1)).toReal := ENNReal.toReal_nonneg
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ε * (p (Set.Icc (-1) 1)).toReal + ε * (q (Set.Icc (-1) 1)).toReal < 1 := by
    generalize (p (Set.Icc (-1) 1)).toReal = P at hP0
    generalize (q (Set.Icc (-1) 1)).toReal = Q at hQ0
    have hden : 0 < 4 * (P + Q) + 4 := by linarith
    refine ⟨1 / (4 * (P + Q) + 4), by positivity, ?_, ?_⟩
    · rw [div_le_div_iff₀ hden (by norm_num)]; linarith
    · rw [← mul_add, div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hφ : IsTest (fun x : ℝ => x * b x) :=
    ⟨contDiff_id.mul b.contDiff, HasCompactSupport.mul_left b.hasCompactSupport⟩
  have hd : deriv (fun x : ℝ => x * b x) 0 = 1 := by
    have he : (fun x : ℝ => x * b x) =ᶠ[nhds 0] id := by
      filter_upwards [b.eventuallyEq_one] with x hx
      simp [hx]
    rw [he.deriv_eq]; simp
  have hb0 : ∀ x : ℝ, ε ≤ |x| → b x = 0 := by
    intro x hx
    apply b.zero_of_le_dist
    simpa [Real.dist_eq] using hx
  have hbound : ∀ x : ℝ, ‖x * b x‖ ≤ ε := by
    intro x
    by_cases hx : ε ≤ |x|
    · simp [hb0 x hx, hε0.le]
    · push Not at hx
      have h1 : |b x| ≤ 1 := by rw [abs_of_nonneg b.nonneg]; exact b.le_one
      calc ‖x * b x‖ = |x| * |b x| := by rw [Real.norm_eq_abs, abs_mul]
        _ ≤ ε * 1 := mul_le_mul hx.le h1 (abs_nonneg _) hε0.le
        _ = ε := mul_one _
  have hzero : ∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → x * b x = 0 := by
    intro x hx
    have hx' : ε ≤ |x| := by
      by_contra hc
      push Not at hc
      apply hx
      have := abs_lt.1 hc
      constructor <;> linarith
    simp [hb0 x hx']
  have key : ∀ μ : Measure ℝ, IsLocallyFiniteMeasure μ →
      |∫ x, x * b x ∂μ| ≤ ε * (μ (Set.Icc (-1) 1)).toReal := by
    intro μ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Set.Icc (-1 : ℝ) 1)
      (f := fun x : ℝ => x * b x) (C := ε) isCompact_Icc.measure_lt_top (fun x _ => hbound x)
    simpa [Measure.real] using this
  have hp := key p inferInstance
  have hq := key q inferInstance
  have h1 := h _ hφ
  rw [hd] at h1
  unfold pair at h1
  have h2 : |(∫ x, x * b x ∂p) - ∫ x, x * b x ∂q| ≤
      ε * (p (Set.Icc (-1) 1)).toReal + ε * (q (Set.Icc (-1) 1)).toReal :=
    (abs_sub _ _).trans (add_le_add hp hq)
  rw [h1] at h2
  have h3 : |(-1 : ℝ)| = 1 := by norm_num
  rw [h3] at h2
  linarith

lemma minimal_of_act (R : Rep) (hn : R.n = 1)
    (hR : ∀ φ, IsTest φ → R.act φ = -(deriv φ 0)) : MinimalOrder R := by
  intro R'' hsame
  rw [hn]
  by_contra hc
  have h0 : R''.n = 0 := by omega
  have := R''.pos_lf 0
  have := R''.neg_lf 0
  apply core (R''.pos 0) (R''.neg 0)
  intro φ hφ
  have h1 := hsame φ hφ
  rw [hR φ hφ] at h1
  rw [← h1, Rep.act, h0]
  simp

lemma summands_of_term (R : Rep) (hn : R.n = 1)
    (hR : ∀ φ, IsTest φ →
      (-1 : ℝ) ^ 1 * pair (R.pos 1) (R.neg 1) (iteratedDeriv 1 φ) = -(deriv φ 0)) :
    SummandsMinimal R := by
  intro k hk1 hk2
  rw [hn] at hk2
  have hk : k = 1 := le_antisymm hk2 hk1
  subst hk
  rintro ⟨j, p, q, hj, hp, hq, hpq⟩
  have hj0 : j = 0 := by omega
  subst hj0
  apply core p q
  intro φ hφ
  have h1 := hpq φ hφ
  rw [hR φ hφ] at h1
  rw [h1]
  simp

end OMA.P_mo_253004

open MeasureTheory OMA.S_mo_253004 OMA.P_mo_253004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro h
  have hsame : SameDist R0 R1 := fun φ hφ => by rw [act_R0, act_R1 hφ]
  have hm := h R0 R1 (minimal_of_act R0 rfl (fun φ _ => act_R0))
    (summands_of_term R0 rfl (fun φ _ => term_R0))
    (minimal_of_act R1 rfl (fun φ hφ => act_R1 hφ))
    (summands_of_term R1 rfl (fun φ hφ => term_R1 hφ)) hsame 1 (le_refl 1)
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : IsTest b := ⟨b.contDiff, b.hasCompactSupport⟩
  have h1 := hm b hb
  have hpos : 0 < ∫ x, b x := b.integral_pos
  have e0 : R0.pos 1 = Measure.dirac 0 := by simp [R0]
  have e1 : R1.pos 1 = Measure.dirac 0 + volume := by simp [R1]
  have e2 : R0.neg 1 = 0 := rfl
  have e3 : R1.neg 1 = 0 := rfl
  rw [e0, e1, e2, e3] at h1
  unfold pair at h1
  rw [integral_add_measure (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
    b.integrable, integral_dirac, integral_zero_measure] at h1
  linarith
