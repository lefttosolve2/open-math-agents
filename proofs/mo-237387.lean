-- Upstream: statements/mo-237387.lean (declaration OMA.S_mo_237387.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_237387
import Mathlib

namespace OMA.S_mo_237387

theorem sb_scs {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (h : IsStrictlyConvexBall X) :
    StrictConvexSpace ℝ X := by
  refine StrictConvexSpace.of_norm_add fun x y hx hy hxy => ?_
  by_cases e : x = y
  · rw [e]
  · exact absurd hxy (h x y hx hy e).ne

theorem sb_p1 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (h : IsStrictlyConvexBall X) :
    (∀ z : X, ‖z‖ = 1 → z ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1)) ∧
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∀ x y : X,
        x ∈ Metric.closedBall (0 : X) 1 → y ∈ Metric.closedBall (0 : X) 1 →
        f x = 1 → f y = 1 → x = y) := by
  haveI := sb_scs h
  constructor
  · intro z hz
    refine ⟨by simp [hz], fun x₁ h₁ x₂ h₂ hseg => ?_⟩
    rw [mem_closedBall_zero_iff] at h₁ h₂
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    by_cases e : x₁ = x₂
    · subst e; simp [← add_smul, hab]
    · exact absurd hz (norm_combo_lt_of_ne h₁ h₂ e ha hb hab).ne
  · intro f hf x y hx hy hfx hfy
    by_contra e
    rw [mem_closedBall_zero_iff] at hx hy
    have hlt := norm_combo_lt_of_ne hx hy e (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have h1 : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = 1 := by
      simp [hfx, hfy]; norm_num
    have h2 := f.le_opNorm ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
    rw [h1, Real.norm_eq_abs, abs_one] at h2
    nlinarith [norm_nonneg ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y), norm_nonneg f]

theorem sb_main :
    -- (1) Strict convexity implies every unit vector is an extreme point of the closed unit ball,
    --     and every unit functional attains 1 at most once on the closed unit ball.
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      IsStrictlyConvexBall X →
      (∀ z : X, ‖z‖ = 1 → z ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1)) ∧
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∀ x y : X,
        x ∈ Metric.closedBall (0 : X) 1 → y ∈ Metric.closedBall (0 : X) 1 →
        f x = 1 → f y = 1 → x = y)) ∧
    -- (2) Under strict convexity + smoothness, any family F of norm-attaining dual extreme points
    --     lifts injectively into primal extreme points, preserving uncountability.
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      IsStrictlyConvexBall X → IsSmoothUnitSphere X →
      ∀ F : Set (X →L[ℝ] ℝ),
        F ⊆ Set.extremePoints ℝ (Metric.closedBall (0 : X →L[ℝ] ℝ) 1) →
        (∀ f ∈ F, ∃ x ∈ Metric.closedBall (0 : X) 1, f x = 1) →
        (∃ φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1), Function.Injective φ) ∧
        (¬ Countable F → ¬ Countable (Set.extremePoints ℝ (Metric.closedBall (0 : X) 1)))) ∧
    -- (3) Real inner product spaces are strictly convex and realize unique Riesz norm attainment.
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H],
      IsStrictlyConvexBall H ∧
      (∀ y : H, ‖y‖ = 1 →
        y ∈ Set.extremePoints ℝ (Metric.closedBall (0 : H) 1) ∧
        ∀ x ∈ Metric.closedBall (0 : H) 1, inner ℝ y x = 1 ↔ x = y)) ∧
    -- (4) Sharpness counterexample in (ℝ × ℝ, ‖·‖_∞): a norm-1 functional attaining 1 at a
    --     non-extreme point of the closed unit ball.
    (‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 ∧
      ((1 : ℝ), (0 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ∧
      ContinuousLinearMap.fst ℝ ℝ ℝ ((1 : ℝ), (0 : ℝ)) = 1 ∧
      ((1 : ℝ), (0 : ℝ)) ∉ Set.extremePoints ℝ (Metric.closedBall (0 : ℝ × ℝ) 1)) := by
  refine ⟨fun X _ _ h => sb_p1 h, ?_, ?_, ?_⟩
  · intro X _ _ h hs F hF hatt
    have key : ∀ f : F, ∃ x : X, ‖x‖ = 1 ∧ (f : X →L[ℝ] ℝ) x = 1 := by
      intro f
      obtain ⟨x, hx, hfx⟩ := hatt f f.2
      have hfn : ‖(f : X →L[ℝ] ℝ)‖ ≤ 1 := by
        have := (hF f.2).1; rwa [mem_closedBall_zero_iff] at this
      rw [mem_closedBall_zero_iff] at hx
      refine ⟨x, le_antisymm hx ?_, hfx⟩
      have h2 := (f : X →L[ℝ] ℝ).le_opNorm x
      rw [hfx, Real.norm_eq_abs, abs_one] at h2
      nlinarith [norm_nonneg x, norm_nonneg (f : X →L[ℝ] ℝ)]
    choose x hx hfx using key
    let φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) :=
      fun f => ⟨x f, (sb_p1 h).1 _ (hx f)⟩
    have hinj : Function.Injective φ := by
      intro f g hfg
      have e : x f = x g := congrArg Subtype.val hfg
      have nf : ‖(f : X →L[ℝ] ℝ)‖ ≤ 1 := by
        have := (hF f.2).1; rwa [mem_closedBall_zero_iff] at this
      have ng : ‖(g : X →L[ℝ] ℝ)‖ ≤ 1 := by
        have := (hF g.2).1; rwa [mem_closedBall_zero_iff] at this
      exact Subtype.ext (hs (x f) (hx f) _ _ nf ng (hfx f) (by rw [e]; exact hfx g))
    refine ⟨⟨φ, hinj⟩, fun hc hc' => hc ?_⟩
    exact hinj.countable
  · intro H _ _
    have hsc : IsStrictlyConvexBall H := by
      intro x y hx hy hxy
      have := norm_combo_lt_of_ne (le_of_eq hx) (le_of_eq hy) hxy (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have e : x + y = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
        rw [smul_add, smul_smul, smul_smul]; norm_num
      rw [e, norm_smul]; simp only [Real.norm_ofNat]; linarith
    refine ⟨hsc, fun y hy => ⟨(sb_p1 hsc).1 y hy, fun x hx => ⟨fun hxy => ?_, ?_⟩⟩⟩
    · rw [mem_closedBall_zero_iff] at hx
      have hcs := real_inner_le_norm y x
      rw [hxy, hy, one_mul] at hcs
      have hn : ‖x‖ = 1 := le_antisymm hx hcs
      have h3 : inner ℝ y x = ‖y‖ * ‖x‖ := by rw [hxy, hy, hn, one_mul]
      rw [inner_eq_norm_mul_iff_real, hy, hn, one_smul, one_smul] at h3
      exact h3.symm
    · rintro rfl
      rw [real_inner_self_eq_norm_sq, hy, one_pow]
  · refine ⟨?_, ?_, rfl, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
      simp only [ContinuousLinearMap.coe_fst', one_mul]
      exact norm_fst_le p
    · simp [Prod.norm_def]
    · intro hext
      have h1 : ((1 : ℝ), (1 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by simp [Prod.norm_def]
      have h2 : ((1 : ℝ), (-1 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by simp [Prod.norm_def]
      have hs : ((1 : ℝ), (0 : ℝ)) ∈ openSegment ℝ ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (-1 : ℝ)) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> simp <;> norm_num⟩
      have := hext.2 h1 h2 hs
      simp [Prod.ext_iff] at this

end OMA.S_mo_237387

theorem OMA.solution : type_of% @OMA.S_mo_237387.main := OMA.S_mo_237387.sb_main
