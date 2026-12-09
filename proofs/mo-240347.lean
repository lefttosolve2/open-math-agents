import OMAStatements.S_mo_240347
import Mathlib

open OMA.S_mo_240347 MeasureTheory Set
open scoped NNReal

private noncomputable def stepFn (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
private noncomputable def paths (x : ℝ) := Measure.dirac (ContinuousMap.const ℝ≥0 x : Path)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240347.main) := by
  intro h
  have hz : Regular (fun _ => 0) :=
    ⟨⟨0, 0, fun _ => ⟨le_rfl, le_rfl⟩⟩, monotoneOn_const.locallyBoundedVariationOn,
      ∅, 0, fun _ _ _ => (LipschitzWith.const 0).lipschitzOnWith⟩
  have hm : Monotone stepFn := by
    intro x y hxy
    unfold stepFn
    split_ifs <;> linarith
  have hs : Regular stepFn := by
    refine ⟨⟨0, 1, fun x => by unfold stepFn; split_ifs <;> norm_num⟩,
      (hm.monotoneOn _).locallyBoundedVariationOn, {0}, 0, ?_⟩
    intro a b hab x hx y hy
    simp only [Finset.coe_singleton, disjoint_singleton_right, mem_Icc] at hab
    rcases not_and_or.mp hab with ha | hb
    · have hi : 0 < a := lt_of_not_ge ha
      simp [stepFn, show 0 ≤ x from by linarith [hx.1], show 0 ≤ y from by linarith [hy.1]]
    · have hi : b < 0 := lt_of_not_ge hb
      simp [stepFn, show ¬ 0 ≤ x from by linarith [hx.2], show ¬ 0 ≤ y from by linarith [hy.2]]
  have hd (x : ℝ) : DiffusionLaw (fun _ => 0) (fun _ => 0) x (paths x) := by
    refine ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac (ContinuousMap.const ℝ≥0 x : Path))), by simp [paths, ae_dirac_eq], ?_⟩
    intro f _ _ s t _ A _
    apply integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
    simp [paths, ae_dirac_eq, generator, Filter.EventuallyEq]
  have hv : value paths 1 stepFn = stepFn := by
    funext x
    rw [value, paths, integral_dirac]
    simp only [ContinuousMap.const_apply]
    have hm' (t : ℝ) : Real.exp (-1 * t) * stepFn x = stepFn x * Real.exp (-t) := by
      rw [neg_one_mul, mul_comm]
    simp_rw [hm']
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hc := h _ _ _ paths 1 hz hz hs hd one_pos
  rw [hv] at hc
  have he : stepFn ⁻¹' Ioi (1/2 : ℝ) = Ici 0 := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_Ici, stepFn]
    split_ifs <;> norm_num [*]
  have ho : IsOpen (stepFn ⁻¹' Ioi (1/2 : ℝ)) := isOpen_Ioi.preimage hc
  rw [he] at ho
  have heq := congrArg (fun s : Set ℝ => 0 ∈ s) ho.interior_eq
  simp [interior_Ici] at heq
