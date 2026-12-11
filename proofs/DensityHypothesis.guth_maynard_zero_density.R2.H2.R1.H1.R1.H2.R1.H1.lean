import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Unit-Interval Packing on `1`-Separated Sets

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H1.R1.H2.R1.H1` by showing that
the half-open unit intervals `(t - 1/2, t + 1/2]` for `t ∈ W` are pairwise disjoint whenever `W`
is `1`-separated and all lie inside `(-1, 4T + 1]` whenever `W ⊆ [0, 4T]`.
-/

open Finset MeasureTheory Set
open scoped BigOperators

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hfCont hfNN T W hT2 hSep hRange
  have hDisj : (W : Set ℝ).PairwiseDisjoint (fun t : ℝ => Set.Ioc (t - 1 / 2) (t + 1 / 2)) := by
    intro x hx y hy hxy
    change Disjoint (Set.Ioc (x - 1 / 2) (x + 1 / 2)) (Set.Ioc (y - 1 / 2) (y + 1 / 2))
    rw [Set.disjoint_left]
    intro u hux huy
    simp only [Set.mem_Ioc] at hux huy
    have hdist : 1 ≤ |x - y| := by simpa [Real.dist_eq] using hSep x hx y hy hxy
    rcases le_or_gt x y with hle | hgt
    · have : y - x ≥ 1 := by rw [abs_of_nonpos (by linarith)] at hdist; linarith
      linarith
    · have : x - y ≥ 1 := by rw [abs_of_pos (by linarith)] at hdist; linarith
      linarith
  have hSub : (⋃ t ∈ W, Set.Ioc (t - 1 / 2) (t + 1 / 2)) ⊆ Set.Ioc (-1 : ℝ) (4 * T + 1) := by
    intro u hu
    simp only [Set.mem_iUnion, Set.mem_Ioc] at hu ⊢
    rcases hu with ⟨t, htW, hlo, hhi⟩
    have ht := hRange t htW
    exact ⟨by linarith, by linarith⟩
  have hIntBig : IntegrableOn f (Set.Ioc (-1 : ℝ) (4 * T + 1)) volume :=
    hfCont.integrableOn_Ioc
  calc
    (∑ t ∈ W, ∫ u in (t - 1 / 2)..(t + 1 / 2), f u)
        = ∑ t ∈ W, ∫ u in Set.Ioc (t - 1 / 2) (t + 1 / 2), f u := by
          apply Finset.sum_congr rfl
          intro t _
          exact intervalIntegral.integral_of_le (by linarith)
    _ = ∫ u in (⋃ t ∈ W, Set.Ioc (t - 1 / 2) (t + 1 / 2)), f u := by
          rw [← MeasureTheory.integral_biUnion_finset W
            (fun t _ => measurableSet_Ioc) hDisj
            (fun t _ => hfCont.integrableOn_Ioc)]
    _ ≤ ∫ u in Set.Ioc (-1 : ℝ) (4 * T + 1), f u := by
          exact MeasureTheory.setIntegral_mono_set hIntBig
            (Filter.Eventually.of_forall hfNN)
            (Filter.Eventually.of_forall hSub)
    _ = ∫ u in (-1 : ℝ)..(4 * T + 1), f u := by
          rw [intervalIntegral.integral_of_le (by linarith)]
