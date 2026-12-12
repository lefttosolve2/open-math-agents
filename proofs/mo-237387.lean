import OMAStatements.S_mo_237387

/-
Crux:
∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
  (∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → ‖x + y‖ < 2) →
  ∀ z : X, ‖z‖ = 1 → z ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1).
-/

import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Prod

open OMA.S_mo_237387
open Set

private theorem sphere_extreme_of_strict {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hs : IsStrictlyConvexBall X)
    {z : X} (hz : ‖z‖ = 1) :
    z ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) := by
  let : StrictConvexSpace ℝ X :=
    StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hxy => (hs x y hx hy hxy).ne
  exact StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : X) one_ne_zero
    (mem_sphere_zero_iff_norm.mpr hz)

private theorem norm_eq_one_of_hit {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1)
    {x : X} (hx : x ∈ Metric.closedBall (0 : X) 1) (hfx : f x = 1) :
    ‖x‖ = 1 := by
  apply le_antisymm (mem_closedBall_zero_iff.mp hx)
  calc
    1 = ‖f x‖ := by rw [hfx, norm_one]
    _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg x)
    _ = ‖x‖ := one_mul _

private theorem eq_of_unit_ball_hits {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hs : IsStrictlyConvexBall X)
    {f : X →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) {x y : X}
    (hx : x ∈ Metric.closedBall (0 : X) 1) (hy : y ∈ Metric.closedBall (0 : X) 1)
    (hfx : f x = 1) (hfy : f y = 1) : x = y := by
  have hnx := norm_eq_one_of_hit hf hx hfx
  have hny := norm_eq_one_of_hit hf hy hfy
  have hsum : 2 ≤ ‖x + y‖ := calc
    2 = ‖f (x + y)‖ := by norm_num [map_add, hfx, hfy]
    _ ≤ ‖f‖ * ‖x + y‖ := f.le_opNorm (x + y)
    _ ≤ 1 * ‖x + y‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = ‖x + y‖ := one_mul _
  by_contra hxy
  exact (not_lt_of_ge hsum) (hs x y hnx hny hxy)

theorem OMA.solution : type_of% @OMA.S_mo_237387.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ _ hs
    exact ⟨fun _ hz => sphere_extreme_of_strict hs hz,
      fun _ hf _ _ hx hy hfx hfy => eq_of_unit_ball_hits hs hf hx hy hfx hfy⟩
  · intro X _ _ hs hsmooth F hF hattain
    choose point hball hhit using (fun f : F => hattain f.1 f.2)
    have hnorm (f : F) : ‖(f : X →L[ℝ] ℝ)‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (extremePoints_subset (hF f.2))
    have hunit (f : F) : ‖point f‖ = 1 :=
      norm_eq_one_of_hit (hnorm f) (hball f) (hhit f)
    let φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) :=
      fun f => ⟨point f, sphere_extreme_of_strict hs (hunit f)⟩
    have hinj : Function.Injective φ := by
      intro f g hfg
      have hpoint : point f = point g := congrArg Subtype.val hfg
      apply Subtype.ext
      exact hsmooth (point f) (hunit f) f.1 g.1 (hnorm f) (hnorm g) (hhit f)
        (by rw [hpoint, hhit g])
    exact ⟨⟨φ, hinj⟩, fun hF' hcount => hF' (hinj.countable)⟩
  · intro H _ _
    have hs : IsStrictlyConvexBall H := by
      intro x y hx hy hxy
      have hsum : ‖x‖ + ‖y‖ = 2 := by norm_num [hx, hy]
      apply lt_of_le_of_ne ((norm_add_le x y).trans_eq hsum)
      intro heq
      exact hxy (eq_of_norm_eq_of_norm_add_eq (hx.trans hy.symm) (heq.trans hsum.symm))
    refine ⟨hs, fun y hy => ⟨sphere_extreme_of_strict hs hy, ?_⟩⟩
    intro x hx
    have hself : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    constructor
    · intro hxy
      have hf : ‖innerSL ℝ y‖ ≤ 1 :=
        (innerSL ℝ y).opNorm_le_bound zero_le_one fun v => by
          simpa only [innerSL_apply_apply, hy, one_mul] using (norm_inner_le_norm (𝕜 := ℝ) y v)
      have hyball : y ∈ Metric.closedBall (0 : H) 1 :=
        mem_closedBall_zero_iff.mpr hy.le
      exact eq_of_unit_ball_hits hs hf hx hyball hxy hself
    · rintro rfl
      exact hself
  · refine ⟨ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ, ?_, rfl, ?_⟩
    · norm_num [mem_closedBall_zero_iff, Prod.norm_def]
    · intro hext
      let a : ℝ × ℝ := (1, 1)
      let b : ℝ × ℝ := (1, -1)
      have ha : a ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
        norm_num [a, mem_closedBall_zero_iff, Prod.norm_def]
      have hb : b ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
        norm_num [b, mem_closedBall_zero_iff, Prod.norm_def]
      have hm : midpoint ℝ a b = ((1 : ℝ), (0 : ℝ)) := by
        norm_num [midpoint_eq_smul_add, a, b, Prod.smul_mk, invOf_eq_inv]
      have hseg : ((1 : ℝ), (0 : ℝ)) ∈ openSegment ℝ a b :=
        hm ▸ midpoint_mem_openSegment a b
      have heq := (mem_extremePoints_iff_left.mp hext).2 a ha b hb hseg
      have hsnd := congrArg Prod.snd heq
      norm_num [a] at hsnd
