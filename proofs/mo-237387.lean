import OMAStatements.S_mo_237387
import Mathlib

open OMA.S_mo_237387 in
/-- Midpoint strict convexity gives a strictly convex space, whose unit vectors are extreme points
and whose norming points are unique; norming points give an injection of `F` into extreme points. -/
theorem OMA.solution : type_of% @OMA.S_mo_237387.main := by
  have P0 : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X →L[ℝ] ℝ), ‖f‖ ≤ 1 →
      ∀ v, f v ≤ ‖v‖ := by
    intro X _ _ f hf v
    have h := f.le_opNorm v
    rw [Real.norm_eq_abs] at h
    calc f v ≤ |f v| := le_abs_self _
      _ ≤ ‖f‖ * ‖v‖ := h
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  have P1a : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X], IsStrictlyConvexBall X →
      ∀ z : X, ‖z‖ = 1 → z ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) := by
    intro X _ _ h z hz
    have : StrictConvexSpace ℝ X :=
      StrictConvexSpace.of_norm_add_ne_two (fun x y hx hy hne => (h x y hx hy hne).ne)
    rw [mem_extremePoints_iff_left]
    refine ⟨by rw [mem_closedBall_zero_iff, hz], fun x₁ h₁ x₂ h₂ hseg => ?_⟩
    by_cases hne : x₁ = x₂
    · subst hne
      rw [openSegment_same] at hseg
      exact (Set.mem_singleton_iff.mp hseg).symm
    · have := openSegment_subset_ball_of_ne h₁ h₂ hne hseg
      rw [mem_ball_zero_iff] at this
      linarith
  have P1b : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X], IsStrictlyConvexBall X →
      ∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∀ x y : X,
        x ∈ Metric.closedBall (0 : X) 1 → y ∈ Metric.closedBall (0 : X) 1 →
        f x = 1 → f y = 1 → x = y := by
    intro X _ _ h f hf x y hx hy hfx hfy
    rw [mem_closedBall_zero_iff] at hx hy
    have hx1 : ‖x‖ = 1 := le_antisymm hx (hfx ▸ P0 X f hf x)
    have hy1 : ‖y‖ = 1 := le_antisymm hy (hfy ▸ P0 X f hf y)
    by_contra hne
    have h2 := h x y hx1 hy1 hne
    have h3 : f (x + y) = 2 := by rw [map_add, hfx, hfy]; norm_num
    linarith [P0 X f hf (x + y)]
  refine ⟨fun X _ _ h => ⟨P1a X h, P1b X h⟩, ?_, ?_, ?_⟩
  · intro X _ _ hsc hsm F hF hatt
    have hfn : ∀ f ∈ F, ‖f‖ ≤ 1 := fun f hf => mem_closedBall_zero_iff.mp (hF hf).1
    choose g hgb hgf using hatt
    have hgn : ∀ f (hf : f ∈ F), ‖g f hf‖ = 1 := fun f hf =>
      le_antisymm (mem_closedBall_zero_iff.mp (hgb f hf)) (hgf f hf ▸ P0 X f (hfn f hf) _)
    let φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) :=
      fun f => ⟨g f.1 f.2, P1a X hsc _ (hgn f.1 f.2)⟩
    have hinj : Function.Injective φ := by
      intro f₁ f₂ he
      have hx : g f₁.1 f₁.2 = g f₂.1 f₂.2 := congrArg Subtype.val he
      apply Subtype.ext
      exact hsm (g f₁.1 f₁.2) (hgn _ _) f₁.1 f₂.1 (hfn _ f₁.2) (hfn _ f₂.2) (hgf _ _)
        (by rw [hx]; exact hgf _ _)
    exact ⟨⟨φ, hinj⟩, fun hFc hc => hFc (by have := hc; exact hinj.countable)⟩
  · intro H _ _
    have hsc : IsStrictlyConvexBall H := by
      intro x y hx hy hne
      have := (norm_midpoint_lt_iff (x := x) (y := y) (by rw [hx, hy])).2 hne
      rw [norm_smul, hx, Real.norm_of_nonneg (by norm_num)] at this
      linarith
    refine ⟨hsc, fun y hy => ⟨P1a H hsc y hy, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
    · exact P1b H hsc (innerSL ℝ y) (le_of_eq (by rw [innerSL_apply_norm, hy])) x y hx
        (by rw [mem_closedBall_zero_iff, hy])
        (by rw [innerSL_apply_apply]; exact h)
        (by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hy]; norm_num)
    · subst h
      rw [real_inner_self_eq_norm_sq, hy]
      norm_num
  · refine ⟨ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ, ?_, rfl, ?_⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def]
      norm_num
    · intro h
      have := (mem_extremePoints.1 h).2 ((1 : ℝ), (1 : ℝ))
        (by rw [mem_closedBall_zero_iff, Prod.norm_def]; norm_num) ((1 : ℝ), (-1 : ℝ))
        (by rw [mem_closedBall_zero_iff, Prod.norm_def]; norm_num)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
      have h2 := congrArg Prod.snd this.1
      norm_num at h2
