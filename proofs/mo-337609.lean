-- Adapted from lefttosolve2/open-math-agents#119847 (Apache-2.0); modified.
import OMAStatements.S_mo_337609
import Mathlib

open OMA.S_mo_337609

open MeasureTheory

namespace OMA.S_mo_337609_disproof

def D : Type := ℝ

noncomputable instance : DecidableEq D := Classical.decEq _

noncomputable instance : MetricSpace D where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : x = z <;>
      simp_all
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    simp [hne] at h

lemma D_dist (x y : D) : dist x y = if x = y then 0 else 1 := rfl

noncomputable instance : MeasurableSpace (D × ℝ) := borel (D × ℝ)

instance : BorelSpace (D × ℝ) := ⟨rfl⟩

def emb (i : D) : ℝ → D × ℝ := fun t => (i, t)

lemma emb_cont (i : D) : Continuous (emb i) := continuous_const.prodMk continuous_id

lemma emb_meas (i : D) : Measurable (emb i) := (emb_cont i).measurable

noncomputable def mu : Measure (D × ℝ) :=
  Measure.sum fun i : D => (volume : Measure ℝ).map (emb i)

lemma mu_apply {s : Set (D × ℝ)} (hs : MeasurableSet s) :
    mu s = ∑' i : D, volume (emb i ⁻¹' s) := by
  rw [mu, Measure.sum_apply _ hs]
  congr 1
  ext i
  rw [Measure.map_apply (emb_meas i) hs]

instance : IsLocallyFiniteMeasure mu := by
  refine ⟨fun x => ⟨Metric.ball x (1/2), Metric.ball_mem_nhds x (by norm_num), ?_⟩⟩
  rw [mu_apply Metric.isOpen_ball.measurableSet]
  have h : ∀ j : D, volume (emb j ⁻¹' Metric.ball x (1/2)) =
      if j = x.1 then volume (Metric.ball x.2 (1/2)) else 0 := by
    intro j
    by_cases hj : j = x.1
    · rw [if_pos hj]
      congr 1
      ext t
      simp only [Set.mem_preimage, Metric.mem_ball, emb, Prod.dist_eq, D_dist, hj, if_true]
      constructor
      · intro ht; exact lt_of_le_of_lt (le_max_right _ _) ht
      · intro ht; exact max_lt (by norm_num) ht
    · rw [if_neg hj]
      have : emb j ⁻¹' Metric.ball x (1/2) = ∅ := by
        ext t
        simp only [Set.mem_preimage, Metric.mem_ball, emb, Prod.dist_eq, D_dist, hj,
          if_false, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (by norm_num) (le_max_left _ _)
      rw [this, measure_empty]
  simp_rw [h]
  rw [tsum_ite_eq]
  exact measure_ball_lt_top

theorem notOuter : ¬ mu.OuterRegular := by
  intro hreg
  have hA : MeasurableSet (Set.univ ×ˢ ({0} : Set ℝ) : Set (D × ℝ)) :=
    (isClosed_univ.prod isClosed_singleton).measurableSet
  have hA0 : mu (Set.univ ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [mu_apply hA]
    have : ∀ i : D, emb i ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) = {0} := by
      intro i; ext t; simp [emb]
    simp [this]
  obtain ⟨U, hAU, hU, hlt⟩ := hreg.outerRegular hA 1 (by rw [hA0]; norm_num)
  rw [mu_apply hU.measurableSet] at hlt
  have hpos : ∀ i : D, 0 < volume (emb i ⁻¹' U) := by
    intro i
    apply IsOpen.measure_pos volume (hU.preimage (emb_cont i))
    exact ⟨0, hAU (by simp [emb])⟩
  have hc := Summable.countable_support_ennreal (ne_top_of_lt hlt)
  have hsupp : Function.support (fun i : D => volume (emb i ⁻¹' U)) = Set.univ := by
    ext i; simp [(hpos i).ne']
  rw [hsupp] at hc
  exact Cardinal.not_countable_real hc

end OMA.S_mo_337609_disproof

open OMA.S_mo_337609_disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337609.main) := by
  intro h
  exact notOuter (h (D × ℝ) mu).1
