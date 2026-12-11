import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `TernaryGoldbachConjecture...H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves exact Haar-to-Lebesgue interval pullback on `AddCircle (1 : ℝ)` via `AddCircle.integral_preimage`
and multiplicative factorization of shifted Fourier sums around `c : ℝ`.
-/

namespace AuxMajorArcPullback

open Finset MeasureTheory Set
open scoped BigOperators

lemma continuous_coe_addCircle : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) :=
  continuous_quotient_mk'

lemma coe_eq_imp_int_sub {x y : ℝ} (h : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) :
    ∃ k : ℤ, x - y = k := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  simp only [zsmul_one] at hk
  push_cast
  linarith

lemma coe_mem_arc_iff_of_mem_Ioc {c δ t : ℝ} (h2δ : 2 * δ < 1)
    (ht : t ∈ Set.Ioc (c - 1 / 2) (c - 1 / 2 + 1)) :
    (t : AddCircle (1 : ℝ)) ∈ (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc (c - δ) (c + δ)) ↔
      t ∈ Set.Icc (c - δ) (c + δ) := by
  constructor
  · rintro ⟨y, hy, heq⟩
    obtain ⟨k, hk⟩ := coe_eq_imp_int_sub heq.symm
    simp only [Set.mem_Ioc] at ht
    simp only [Set.mem_Icc] at hy
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
    have hk_lt : (k : ℝ) < (1 : ℝ) := by linarith
    have hk_gt_Z : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt_Z : k < (1 : ℤ) := by exact_mod_cast hk_lt
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero] at hk
    have hty : t = y := by linarith
    rwa [hty]
  · exact fun hmem => ⟨t, hmem, rfl⟩

lemma arc_haar_eq_intervalIntegral (c δ : ℝ) (hδ0 : 0 ≤ δ) (h2δ : 2 * δ < 1)
    (G : AddCircle (1 : ℝ) → ℂ) :
    ∫ x in (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc (c - δ) (c + δ)), G x ∂AddCircle.haarAddCircle =
      ∫ β in (-δ)..δ, G (((c + β : ℝ) : AddCircle (1 : ℝ))) := by
  set S : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc (c - δ) (c + δ)
  have hS : MeasurableSet S :=
    (isCompact_Icc.image continuous_coe_addCircle).isClosed.measurableSet
  rw [← MeasureTheory.integral_indicator hS, AddCircle.integral_haarAddCircle, inv_one, one_smul]
  rw [← AddCircle.integral_preimage 1 (c - 1 / 2) (S.indicator G)]
  have hcongr : EqOn (fun t : ℝ => S.indicator G (t : AddCircle (1 : ℝ)))
      ((Set.Icc (c - δ) (c + δ)).indicator (fun t : ℝ => G (t : AddCircle (1 : ℝ))))
      (Set.Ioc (c - 1 / 2) (c - 1 / 2 + 1)) := by
    intro t ht
    by_cases hmem : t ∈ Set.Icc (c - δ) (c + δ)
    · have hS_mem : (t : AddCircle (1 : ℝ)) ∈ S := (coe_mem_arc_iff_of_mem_Ioc h2δ ht).mpr hmem
      simp [Set.indicator_of_mem, hmem, hS_mem]
    · have hS_nmem : (t : AddCircle (1 : ℝ)) ∉ S := fun hs => hmem ((coe_mem_arc_iff_of_mem_Ioc h2δ ht).mp hs)
      simp [Set.indicator_of_notMem, hmem, hS_nmem]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr]
  rw [MeasureTheory.integral_indicator measurableSet_Icc]
  have hsub : Set.Icc (c - δ) (c + δ) ⊆ Set.Ioc (c - 1 / 2) (c - 1 / 2 + 1) := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    simp only [Set.mem_Ioc]
    constructor <;> linarith
  rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by linarith : c - δ ≤ c + δ)]
  have hshift := intervalIntegral.integral_comp_add_left (fun t : ℝ => G (t : AddCircle (1 : ℝ))) c (a := -δ) (b := δ)
  have ha_eq : c + -δ = c - δ := by ring
  rw [ha_eq] at hshift
  exact hshift.symm

lemma fourier_map_add (m : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier m (x + y) = fourier m x * fourier m y := by
  simp_rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

end AuxMajorArcPullback

open Finset MeasureTheory AuxMajorArcPullback in
open scoped BigOperators in
theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro c δ hδ0 h2δ G _hG
    exact arc_haar_eq_intervalIntegral c δ hδ0 h2δ G
  · intro n w c β
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcoe : (((c + β : ℝ) : AddCircle (1 : ℝ))) = (c : AddCircle (1 : ℝ)) + (β : AddCircle (1 : ℝ)) := rfl
    rw [hcoe, fourier_map_add, mul_assoc]
