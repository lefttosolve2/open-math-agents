import OMAStatements.S_mo_484262
import Mathlib

open MeasureTheory Filter Set
open scoped Topology

noncomputable def a (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

noncomputable def Φ (x t : ℝ) : ℝ := if 0 ≤ x then x + max t 0 else x

theorem am : Measurable a :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

theorem ab (x : ℝ) : 0 ≤ a x ∧ a x ≤ 1 := by unfold a; split_ifs <;> norm_num

theorem a1 {y : ℝ} (h : 0 ≤ y) : a y = 1 := if_pos h

theorem a0 {y : ℝ} (h : y < 0) : a y = 0 := if_neg h.not_ge

theorem Ic (u : ℝ → ℝ) (c t r : ℝ) (h : t ≤ r) (hu : ∀ s ∈ Icc t r, a (u s) = c) :
    ∫ s in t..r, a (u s) = (r - t) * c := by
  rw [intervalIntegral.integral_congr (g := fun _ => c)
    fun s hs => hu s (by rwa [uIcc_of_le h] at hs)]
  simp

theorem Φc (x : ℝ) : Continuous (Φ x) := by unfold Φ; split_ifs <;> fun_prop

theorem Φn (x t : ℝ) (ht : t < 0) : Φ x t = x := by
  unfold Φ; split_ifs <;> simp [max_eq_right ht.le]

theorem Φi (x t : ℝ) (ht : 0 ≤ t) : Φ x t = x + ∫ s in (0 : ℝ)..t, a (Φ x s) := by
  by_cases hx : 0 ≤ x
  · rw [Ic _ 1 0 t ht fun s hs => a1 (by simp only [Φ, hx, if_true]; have := hs.1; positivity)]
    simp [Φ, hx, max_eq_left ht]
  · rw [Ic _ 0 0 t ht fun s _ => a0 (by simp only [Φ, hx, if_false]; linarith)]
    simp [Φ, hx]

theorem uq (x : ℝ) (u : ℝ → ℝ) (hu : Continuous u) (h1 : ∀ t < 0, u t = x)
    (h2 : ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, a (u s)) : u = Φ x := by
  have hI : ∀ b c, IntervalIntegrable (fun s => a (u s)) volume b c := fun b c =>
    (intervalIntegrable_const (c := 1)).mono_fun' (am.comp hu.measurable).aestronglyMeasurable
      (Eventually.of_forall fun s => abs_le.2 ⟨by linarith [(ab (u s)).1], (ab (u s)).2⟩)
  funext t
  rcases lt_or_ge t 0 with ht | ht
  · rw [h1 t ht, Φn x t ht]
  have hge : ∀ s ≥ 0, x ≤ u s := by
    intro s hs
    rw [h2 s hs]
    have := intervalIntegral.integral_nonneg (μ := volume) hs (fun r _ => (ab (u r)).1)
    linarith
  by_cases hx : 0 ≤ x
  · rw [h2 t ht, Ic u 1 0 t ht fun s hs => a1 (hx.trans (hge s hs.1))]
    simp [Φ, hx, max_eq_left ht]
  · push Not at hx
    have key : Icc 0 t ⊆ {r | u r = x} := by
      apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      · exact (isClosed_eq hu continuous_const).inter isClosed_Icc
      · show u 0 = x
        rw [h2 0 le_rfl]; simp
      · rintro r ⟨hr, hr0, -⟩
        simp only [Set.mem_ofPred_eq] at hr
        have hev : ∀ᶠ v in 𝓝 r, u v < 0 :=
          hu.continuousAt.eventually (gt_mem_nhds (by rw [hr]; exact hx))
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
        have hmem : Ioo r (r + ε) ∈ 𝓝[>] r := Ioo_mem_nhdsGT (by linarith)
        filter_upwards [hmem] with v hv
        show u v = x
        rw [h2 v (hr0.trans hv.1.le), ← intervalIntegral.integral_add_adjacent_intervals
          (hI 0 r) (hI r v), Ic u 0 r v hv.1.le fun s hs => a0 (hball (by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hv.2]))]
        have := h2 r hr0; rw [hr] at this; linarith
    have := key ⟨ht, le_rfl⟩
    simp only [Set.mem_ofPred_eq] at this
    rw [this]; simp [Φ, not_le.2 hx]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484262.main) := by
  intro h
  have hΦm : ∀ t, Measurable (fun x => Φ x t) := fun t =>
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_id.add_const _) measurable_id
  have hseq : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [neg_zero] using h1.neg
  have hw : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => ∫ x, g x ∂(Measure.dirac (-(1 / ((n : ℝ) + 1)))))
        atTop (𝓝 (∫ x, g x ∂(Measure.dirac (0 : ℝ)))) := by
    intro g
    simp only [MeasureTheory.integral_dirac]
    exact (g.continuous.tendsto 0).comp hseq
  have H := h a am ab Φ
    (fun x => ⟨Φ x, ⟨Φc x, Φn x, Φi x⟩, fun u hu => uq x u hu.1 hu.2.1 hu.2.2⟩)
    (fun x => ⟨Φc x, Φn x, Φi x⟩) hΦm
    (fun n => Measure.dirac (-(1 / ((n : ℝ) + 1)))) (Measure.dirac 0)
    (fun _ => inferInstance) inferInstance hw 1 zero_le_one
    (.ofNormedAddCommGroup Real.cos Real.continuous_cos 1 Real.abs_cos_le_one)
  have hval : ∀ n : ℕ, Φ (-(1 / ((n : ℝ) + 1))) 1 = -(1 / ((n : ℝ) + 1)) := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    unfold Φ; rw [if_neg (by linarith)]
  simp only [Measure.map_dirac' (hΦm 1), MeasureTheory.integral_dirac, hval,
    show Φ 0 1 = 1 by simp [Φ], BoundedContinuousFunction.coe_ofNormedAddCommGroup] at H
  have := tendsto_nhds_unique H ((Real.continuous_cos.tendsto 0).comp hseq)
  rw [Real.cos_zero] at this
  linarith [Real.cos_one_le]
