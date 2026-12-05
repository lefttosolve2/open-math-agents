import OMAStatements.S_mo_212581
open OMA.S_mo_212581
open MeasureTheory
namespace OMAAux_S_mo_212581

theorem main_aux :
    ¬ ∀ (a b : ℝ), a < b →
      ∀ (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ), (∀ k, ContDiff ℝ (⊤ : ℕ∞) (c k)) →
        ∀ u : ℝ → ℝ, InDistKer a b c u →
          ∀ ε : ℝ, 0 < ε →
            ∃ v : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Icc a b) ∧ InDistKer a b c v ∧
              (∫ x in a..b, (u x - v x) ^ 2) < ε  := by
  intro H
  obtain ⟨c, hc⟩ : ∃ c : Fin 2 → ℝ → ℝ, c = ![fun _ => 0, fun x => x] := ⟨_, rfl⟩
  have hcs : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (c k) := by
    intro k; rw [hc]; fin_cases k
    · exact contDiff_const
    · exact contDiff_id
  have hsum : ∀ (φ : ℝ → ℝ) (x : ℝ),
      (∑ k : Fin (1 + 1), (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => c k t * φ t) x)
        = - deriv (fun t => t * φ t) x := by
    intro φ x
    rw [Fin.sum_univ_two, hc]
    simp [iteratedDeriv_one]
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = Set.indicator (Set.Ioi 0) (fun _ => (1:ℝ)) := ⟨_, rfl⟩
  have hum : MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Icc (-1:ℝ) 1)) := by
    rw [hu]; exact (MeasureTheory.memLp_const 1).indicator measurableSet_Ioi
  have hsupp : ∀ φ : ℝ → ℝ, tsupport φ ⊆ Set.Ioo (-1) 1 → φ (-1) = 0 ∧ φ 1 = 0 := by
    intro φ h
    constructor
    · exact image_eq_zero_of_notMem_tsupport (fun hx => lt_irrefl _ (h hx).1)
    · exact image_eq_zero_of_notMem_tsupport (fun hx => lt_irrefl _ (h hx).2)
  have hdw : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ x, HasDerivAt (fun t => t * φ t) (deriv (fun t => t * φ t) x) x) ∧
      Continuous (deriv (fun t => t * φ t)) := by
    intro φ hφ
    have hw : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t * φ t) := contDiff_id.mul hφ
    exact ⟨fun x => (hw.differentiable (by simp) x).hasDerivAt, hw.continuous_deriv (by simp)⟩
  have huK : InDistKer (-1) 1 c u := by
    refine ⟨hum, fun φ hφ _ hsup => ?_⟩
    obtain ⟨hd, hdc⟩ := hdw φ hφ
    simp only [hsum]
    have hint : ∀ p q : ℝ, IntervalIntegrable (fun x => u x * -deriv (fun t => t * φ t) x)
        MeasureTheory.volume p q := by
      intro p q
      have e : (fun x => u x * -deriv (fun t => t * φ t) x)
          = Set.indicator (Set.Ioi 0) (fun x => -deriv (fun t => t * φ t) x) := by
        funext x; rw [hu]
        by_cases hx : x ∈ Set.Ioi (0:ℝ)
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
      rw [e, intervalIntegrable_iff]
      exact (intervalIntegrable_iff.mp (hdc.neg.intervalIntegrable p q)).indicator measurableSet_Ioi
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1)]
    have h1 : ∫ x in (-1:ℝ)..0, u x * -deriv (fun t => t * φ t) x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      show u x * _ = 0
      rw [hu, Set.indicator_of_notMem (by simpa using hx.2), zero_mul]
    have h2 : ∫ x in (0:ℝ)..1, u x * -deriv (fun t => t * φ t) x
        = ∫ x in (0:ℝ)..1, -deriv (fun t => t * φ t) x := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun x hx => ?_))
      rw [Set.uIoc_of_le (by norm_num)] at hx
      rw [hu, Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from hx.1), one_mul]
    rw [h1, h2, intervalIntegral.integral_neg, zero_add,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hdc.intervalIntegrable _ _),
      (hsupp φ hsup).2]
    simp
  obtain ⟨v, hv, hvK, hclose⟩ := H (-1) 1 (by norm_num) 1 c hcs u huK (1/4) (by norm_num)
  have hvd : ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Ioo (-1) 1) := hv.mono Set.Ioo_subset_Icc_self
  have hvat : ∀ x ∈ Set.Ioo (-1:ℝ) 1, HasDerivAt v (deriv v x) x := fun x hx =>
    ((hvd.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hvc : ContinuousOn (deriv v) (Set.Ioo (-1) 1) := hvd.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hvcc : ContinuousOn v (Set.Icc (-1) 1) := hv.continuousOn
  have hzero : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo (-1:ℝ) 1 → x * deriv v x = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((continuousOn_id.mul hvc).locallyIntegrableOn measurableSet_Ioo) (fun φ hφ hφc hsup => ?_)
    obtain ⟨hd, hdc⟩ := hdw φ hφ
    have h0 := hvK.2 φ hφ hφc hsup
    simp only [hsum] at h0
    have hφ1 := hsupp φ hsup
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (-1:ℝ)) (b := 1) (u := v) (u' := deriv v) (v := fun t => t * φ t)
      (v' := deriv (fun t => t * φ t))
      (by rwa [Set.uIcc_of_le (by norm_num)])
      (continuous_id.mul hφ.continuous).continuousOn
      (fun x hx => hvat x (by simpa using hx))
      (fun x _ => hd x)
    have hA : IntervalIntegrable (deriv v) MeasureTheory.volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      have hw : ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Icc (-1) 1) := hv
      have hcw : ContinuousOn (derivWithin v (Set.Icc (-1) 1)) (Set.Icc (-1) 1) :=
        hw.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
      refine ((hcw.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun (fun x hx => ?_)
        measurableSet_Ioo
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    specialize hibp hA (hdc.intervalIntegrable _ _)
    have h4 : ∫ x in (-1:ℝ)..1, v x * deriv (fun t => t * φ t) x = 0 := by
      have : (fun x => v x * -deriv (fun t => t * φ t) x) = fun x => -(v x * deriv (fun t => t * φ t) x) := by
        funext x; ring
      rw [this, intervalIntegral.integral_neg, neg_eq_zero] at h0
      exact h0
    rw [h4, hφ1.1, hφ1.2] at hibp
    simp only [mul_zero, sub_zero, zero_sub] at hibp
    have h5 : ∫ x in (-1:ℝ)..1, deriv v x * (x * φ x) = 0 := neg_eq_zero.mp hibp.symm
    rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := (-1:ℝ)) (b := 1)]
    · rw [← h5]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      simp only [smul_eq_mul, Pi.mul_apply, id]; ring
    · intro x hx
      have : φ x ≠ 0 := fun h => hx (by simp [h])
      exact Set.Ioo_subset_Ioc_self (hsup (subset_tsupport φ this))
  have hdv : Set.EqOn (deriv v) 0 (Set.Ioo (-1) 1) := by
    refine MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := MeasureTheory.volume) ?_ isOpen_Ioo hvc
      continuousOn_const
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    have h0 : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 0 := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [hzero, h0] with x h1 h2 hx
    exact (mul_eq_zero.mp (h1 hx)).resolve_left h2
  have hconst : ∀ x ∈ Set.Ioo (-1:ℝ) 1, v x = v 0 := by
    intro x hx
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (hvd.differentiableOn (by simp)) hdv hx
      (by norm_num)
  have hae : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 1 := by
    simp [MeasureTheory.ae_iff]
  have hint : ∀ p q : ℝ, -1 ≤ p → p ≤ q → q ≤ 1 → ∀ k : ℝ, (∀ x ∈ Set.Ioc p q, u x = k) →
      ∫ x in p..q, (u x - v x) ^ 2 = (q - p) * (k - v 0) ^ 2 := by
    intro p q hp hpq hq k hk
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (k - v 0) ^ 2), intervalIntegral.integral_const,
      smul_eq_mul]
    filter_upwards [hae] with x h1 hx
    rw [Set.uIoc_of_le hpq] at hx
    have hxI : x ∈ Set.Ioo (-1:ℝ) 1 :=
      ⟨lt_of_le_of_lt hp hx.1, lt_of_le_of_ne (le_trans hx.2 hq) h1⟩
    rw [hk x hx, hconst x hxI]
  have e1 := hint (-1) 0 (by norm_num) (by norm_num) (by norm_num) 0 (fun x hx => by
    rw [hu, Set.indicator_of_notMem (by simpa using hx.2)])
  have e2 := hint 0 1 (by norm_num) (by norm_num) (by norm_num) 1 (fun x hx => by
    rw [hu, Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from hx.1)])
  have hii : ∀ p q : ℝ, -1 ≤ p → p ≤ q → q ≤ 1 → ∀ k : ℝ, (∀ x ∈ Set.Ioc p q, u x = k) →
      IntervalIntegrable (fun x => (u x - v x) ^ 2) MeasureTheory.volume p q := by
    intro p q hp hpq hq k hk
    refine (intervalIntegrable_const (c := (k - v 0) ^ 2)).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with x h1 hx
    rw [Set.uIoc_of_le hpq] at hx
    have hxI : x ∈ Set.Ioo (-1:ℝ) 1 :=
      ⟨lt_of_le_of_lt hp hx.1, lt_of_le_of_ne (le_trans hx.2 hq) h1⟩
    rw [hk x hx, hconst x hxI]
  have i1 := hii (-1) 0 (by norm_num) (by norm_num) (by norm_num) 0 (fun x hx => by
    rw [hu, Set.indicator_of_notMem (by simpa using hx.2)])
  have i2 := hii 0 1 (by norm_num) (by norm_num) (by norm_num) 1 (fun x hx => by
    rw [hu, Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from hx.1)])
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2] at hclose
  nlinarith [sq_nonneg (v 0 - 1/2)]
end OMAAux_S_mo_212581

theorem OMA.solution : type_of% @OMA.S_mo_212581.main := by exact @OMAAux_S_mo_212581.main_aux
