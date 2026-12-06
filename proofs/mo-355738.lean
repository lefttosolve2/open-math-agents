import OMAStatements.S_mo_355738
import Mathlib

namespace OMA.P_mo_355738

open Filter

lemma neg_abs_not_diff : ¬ DifferentiableAt ℝ (fun y : ℝ => -|y|) 0 := by
  intro h
  have hd : HasDerivAt (fun y : ℝ => -|y|) (deriv (fun y : ℝ => -|y|) 0) 0 := h.hasDerivAt
  have hslope := hd.tendsto_slope_zero
  have hpos : Tendsto (fun _ : ℝ => (-1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (fun y : ℝ => -|y|) 0)) := by
    have hle : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {(0 : ℝ)}ᶜ :=
      nhdsWithin_mono 0 (fun y hy => ne_of_gt hy)
    refine (hslope.mono_left hle).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : (0 : ℝ) < y := hy
    simp [abs_of_pos hy0, ne_of_gt hy0]
  have hneg : Tendsto (fun _ : ℝ => (1 : ℝ)) (nhdsWithin 0 (Set.Iio 0)) (nhds (deriv (fun y : ℝ => -|y|) 0)) := by
    have hle : nhdsWithin (0 : ℝ) (Set.Iio 0) ≤ nhdsWithin 0 {(0 : ℝ)}ᶜ :=
      nhdsWithin_mono 0 (fun y hy => ne_of_lt hy)
    refine (hslope.mono_left hle).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y < (0 : ℝ) := hy
    simp [abs_of_neg hy0, ne_of_lt hy0]
  have h1 : (-1 : ℝ) = deriv (fun y : ℝ => -|y|) 0 := tendsto_nhds_unique tendsto_const_nhds hpos
  have h2 : (1 : ℝ) = deriv (fun y : ℝ => -|y|) 0 := tendsto_nhds_unique tendsto_const_nhds hneg
  linarith

end OMA.P_mo_355738

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355738.main) := by
  intro hmain
  let F : ℝ × ℝ → ℝ := fun p => p.1 + |p.2|
  have hconv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb _
    simp only [F, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    have htri : |a * p.2 + b * q.2| ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    linarith
  have hsub : ∀ p, ∃ a b : ℝ, ∀ q : ℝ × ℝ, F p + a * (q.1 - p.1) + b * (q.2 - p.2) ≤ F q := by
    intro p
    refine ⟨1, if 0 ≤ p.2 then 1 else -1, fun q => ?_⟩
    simp only [F]
    split_ifs with hp
    · have hq : q.2 ≤ |q.2| := le_abs_self q.2
      rw [abs_of_nonneg hp]
      linarith
    · have hq : -q.2 ≤ |q.2| := neg_le_abs q.2
      rw [abs_of_neg (lt_of_not_ge hp)]
      linarith
  have h00 : F (0, 0) = 0 := by simp [F]
  have hderiv : HasDerivAt (fun x => F (x, 0)) 1 0 := by
    have heq : (fun x : ℝ => F (x, 0)) = id := by
      ext x
      simp [F]
    rw [heq]
    exact hasDerivAt_id 0
  have huniq : ∀ y : ℝ, ∃! x : ℝ, F (x, y) = 0 := by
    intro y
    refine ⟨-|y|, by simp [F], fun x hx => ?_⟩
    simp only [F] at hx
    linarith
  obtain ⟨g, hg_zero, hg_cond⟩ := hmain F hconv hsub h00 hderiv huniq
  have hg0 : g 0 = 0 := by
    have h0 := hg_zero.self_of_nhds
    simp only [F, abs_zero, add_zero] at h0
    exact h0
  have hgeq : g =ᶠ[nhds 0] (fun y : ℝ => -|y|) := by
    filter_upwards [hg_zero] with y hy
    simp only [F] at hy
    linarith
  rcases hg_cond with hdiff | ⟨s, hs⟩
  · exact OMA.P_mo_355738.neg_abs_not_diff (hdiff.congr_of_eventuallyEq hgeq.symm)
  · have hle : ∀ᶠ y in nhds (0 : ℝ), s * y ≤ -|y| := by
      filter_upwards [hg_zero, hs] with y hy1 hy2
      simp only [F] at hy1
      linarith
    rw [Metric.eventually_nhds_iff] at hle
    obtain ⟨ε, hε, hball⟩ := hle
    have hpos : s * (ε / 2) ≤ -|ε / 2| := hball (by simp [Real.dist_eq, abs_of_pos hε, hε])
    have hneg : s * (-(ε / 2)) ≤ -|-(ε / 2)| := hball (by simp [Real.dist_eq, abs_of_pos hε, hε])
    rw [abs_of_pos (half_pos hε)] at hpos
    rw [abs_neg, abs_of_pos (half_pos hε)] at hneg
    have h1 : s ≤ -1 := by nlinarith
    have h2 : 1 ≤ s := by nlinarith
    linarith
