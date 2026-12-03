import OMAStatements.S_arxiv_2102_06085

namespace OMA.X_arxiv_2102_06085

open Set MeasureTheory
open scoped ENNReal NNReal Topology

lemma image_countable {e : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (he : ∀ x ∈ U, HasDerivAt e 0 x) : (e '' U).Countable := by
  refine (countable_range fun q : ℚ => e q).mono ?_
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨q, hl, hr⟩ := exists_rat_btwn (by linarith : x - δ < x + δ)
  have hq : (q : ℝ) ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨q, ?_⟩
  have hderiv (z : ℝ) (hz : z ∈ Metric.ball x δ) := he z (hball hz)
  have hnorm := (convex_ball x δ).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun z hz => (hderiv z hz).differentiableAt)
    (fun z hz => by rw [(hderiv z hz).deriv, norm_zero])
    (Metric.mem_ball_self hδ) hq
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hnorm

end OMA.X_arxiv_2102_06085

open OMA.X_arxiv_2102_06085 Set MeasureTheory
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06085.main := by
  intro T θ e B hθ _ ⟨C, hhold⟩ hB hsub hnull he t ht
  let U := Ioo (0 : ℝ) T \ B
  have hU : IsOpen U := isOpen_Ioo.inter hB.isOpen_compl
  have he' (x : ℝ) (hx : x ∈ U) : HasDerivAt e 0 x :=
    (he x ⟨Ioo_subset_Icc_self hx.1, hx.2⟩).hasDerivAt (Icc_mem_nhds hx.1.1 hx.1.2)
  have hU0 : volume (e '' U) = 0 := (image_countable hU he').measure_zero _
  have hB0 : volume (e '' B) = 0 := by
    have hh := (hhold.mono hsub).hausdorffMeasure_image_le hθ (show (0 : ℝ) ≤ 1 by norm_num)
    simpa only [hausdorffMeasure_real, mul_one, hnull, mul_zero, nonpos_iff_eq_zero] using hh
  have hends : volume {e 0, e T} = 0 :=
    ((finite_singleton (e T)).insert (e 0)).countable.measure_zero _
  have hcov : e '' Icc 0 T ⊆ e '' B ∪ (e '' U ∪ {e 0, e T}) := by
    rintro y ⟨x, hx, rfl⟩
    by_cases hb : x ∈ B
    · exact Or.inl (mem_image_of_mem _ hb)
    by_cases h₀ : x = 0
    · subst x
      exact Or.inr (Or.inr (by simp))
    by_cases hT : x = T
    · subst x
      exact Or.inr (Or.inr (by simp))
    exact Or.inr (Or.inl ⟨x, ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm h₀), lt_of_le_of_ne hx.2 hT⟩, hb⟩, rfl⟩)
  have hzero : volume (e '' Icc 0 T) = 0 :=
    measure_mono_null hcov (measure_union_null hB0 (measure_union_null hU0 hends))
  have hconn := (isPreconnected_Icc.image e (hhold.continuousOn hθ)).ordConnected
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have he0 := mem_image_of_mem e h0
  have het := mem_image_of_mem e ht
  rcases lt_trichotomy (e t) (e 0) with h | h | h
  · have hz := measure_mono_null (hconn.out het he0) hzero
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hz
    linarith
  · exact h
  · have hz := measure_mono_null (hconn.out he0 het) hzero
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hz
    linarith
