import OMAStatements.S_mo_237387
import Mathlib

/-!
Midpoint strict convexity of the unit sphere makes the space a `StrictConvexSpace`, whose
unit sphere consists of extreme points of the closed unit ball. A functional of norm at most
one equal to `1` at a point of the ball forces that point onto the sphere; two such points
would have a sum of norm `2`, so they coincide. Choosing for each dual extreme point the
point where it attains `1` gives a map into the primal extreme points, injective by
smoothness, which transfers uncountability. Inner product spaces satisfy the midpoint
condition by the parallelogram law, and `innerSL y` has norm `1`. In the sup norm,
`(1, 0)` is the midpoint of `(1, 1)` and `(1, -1)`.
-/

open OMA.S_mo_237387 in
theorem OMA.solution : type_of% @OMA.S_mo_237387.main := by
  have bound : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X →L[ℝ] ℝ),
      ‖f‖ ≤ 1 → ∀ v : X, f v ≤ ‖v‖ := by
    intro X _ _ f hf v
    calc f v ≤ |f v| := le_abs_self _
      _ = ‖f v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have unit : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X →L[ℝ] ℝ),
      ‖f‖ ≤ 1 → ∀ x : X, x ∈ Metric.closedBall (0 : X) 1 → f x = 1 → ‖x‖ = 1 := by
    intro X _ _ f hf x hx hfx
    have h1 := mem_closedBall_zero_iff.1 hx
    have h2 := bound X f hf x
    linarith
  have P1 : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      IsStrictlyConvexBall X →
      (∀ z : X, ‖z‖ = 1 → z ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1)) ∧
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∀ x y : X,
        x ∈ Metric.closedBall (0 : X) 1 → y ∈ Metric.closedBall (0 : X) 1 →
        f x = 1 → f y = 1 → x = y) := by
    intro X _ _ hS
    have hsc : StrictConvexSpace ℝ X :=
      StrictConvexSpace.of_norm_add_ne_two (fun x y hx hy hne => (hS x y hx hy hne).ne)
    constructor
    · intro z hz
      exact StrictConvexSpace.sphere_subset_extremePoints_closedBall 0 one_ne_zero
        (mem_sphere_zero_iff_norm.2 hz)
    · intro f hf x y hx hy hfx hfy
      by_contra hne
      have h1 := hS x y (unit X f hf x hx hfx) (unit X f hf y hy hfy) hne
      have h2 := bound X f hf (x + y)
      rw [map_add, hfx, hfy] at h2
      linarith
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro X _ _ hS hsm F hFsub hatt
    have hfn : ∀ f ∈ F, ‖f‖ ≤ 1 := fun f hf =>
      mem_closedBall_zero_iff.1 (extremePoints_subset (hFsub hf))
    have hch : ∀ f : F, ∃ x : X, x ∈ Metric.closedBall (0 : X) 1 ∧ f.1 x = 1 :=
      fun f => hatt f.1 f.2
    choose g hg using hch
    have hg1 : ∀ f : F, ‖g f‖ = 1 := fun f => unit X f.1 (hfn f.1 f.2) (g f) (hg f).1 (hg f).2
    let φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) :=
      fun f => ⟨g f, (P1 X hS).1 (g f) (hg1 f)⟩
    have inj : Function.Injective φ := by
      intro f₁ f₂ heq
      have hx : g f₁ = g f₂ := congrArg Subtype.val heq
      apply Subtype.ext
      exact hsm (g f₁) (hg1 f₁) f₁.1 f₂.1 (hfn f₁.1 f₁.2) (hfn f₂.1 f₂.2) (hg f₁).2
        (by rw [hx]; exact (hg f₂).2)
    exact ⟨⟨φ, inj⟩, fun hF hE => hF inj.countable⟩
  · intro H _ _
    have hS : IsStrictlyConvexBall H := by
      intro x y hx hy hne
      have h1 := norm_add_sq_real x y
      have h2 := norm_sub_sq_real x y
      have h3 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      rw [hx, hy] at h1 h2
      nlinarith [norm_nonneg (x + y), mul_pos h3 h3]
    refine ⟨hS, fun y hy => ⟨(P1 H hS).1 y hy, fun x hx => ?_⟩⟩
    have hf : ‖innerSL ℝ y‖ ≤ 1 := by rw [innerSL_apply_norm, hy]
    have hyb : y ∈ Metric.closedBall (0 : H) 1 := mem_closedBall_zero_iff.2 hy.le
    have hyy : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    constructor
    · intro hxy
      exact (P1 H hS).2 (innerSL ℝ y) hf x y hx hyb (by rw [innerSL_apply_apply]; exact hxy)
        (by rw [innerSL_apply_apply]; exact hyy)
    · rintro rfl
      exact hyy
  · have m : ∀ a b : ℝ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (a, b) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 :=
      fun a b ha hb => by
        rw [mem_closedBall_zero_iff, Prod.norm_mk]
        exact max_le ha hb
    refine ⟨by apply ContinuousLinearMap.norm_fst_le, m 1 0 (by norm_num) (by norm_num),
      rfl, fun h => ?_⟩
    have hseg : ((1 : ℝ), (0 : ℝ)) ∈ openSegment ℝ ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (-1 : ℝ)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        Prod.ext (by norm_num) (by norm_num)⟩
    have := ((mem_extremePoints.1 h).2 _ (m 1 1 (by norm_num) (by norm_num)) _
      (m 1 (-1) (by norm_num) (by norm_num)) hseg).1
    have h2 := congrArg Prod.snd this
    norm_num at h2
