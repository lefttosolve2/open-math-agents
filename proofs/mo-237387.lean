import OMAStatements.S_mo_237387
import Mathlib

-- Problem: mo-237387
-- Upstream: https://mathoverflow.net/questions/237387
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_237387

theorem OMA.solution : type_of% @OMA.S_mo_237387.main := by
  have extreme {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (h : IsStrictlyConvexBall X) (x : X) (hx : ‖x‖ = 1) :
      x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) := by
    let : StrictConvexSpace ℝ X := StrictConvexSpace.of_norm_add_ne_two
      fun a b ha hb hn => (h a b ha hb hn).ne
    exact StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : X) one_ne_zero
      (by simpa using hx)
  have bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (f : X →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (x : X) : f x ≤ ‖x‖ := by
    exact (le_abs_self _).trans ((f.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) hf))
  have unit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (f : X →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (x : X)
      (hx : x ∈ Metric.closedBall (0 : X) 1) (he : f x = 1) : ‖x‖ = 1 :=
    le_antisymm (by simpa using hx) (he ▸ bound f hf x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ _ h
    refine ⟨extreme h, ?_⟩
    intro f hf x y hx hy fx fy
    by_contra hn
    have hl := h x y (unit f hf x hx fx) (unit f hf y hy fy) hn
    have hb := bound f hf (x + y)
    rw [map_add, fx, fy] at hb
    linarith
  · intro X _ _ h hs F hF ha
    choose p hp he using fun f : F => ha f.val f.property
    have hn (f : F) : ‖f.val‖ ≤ 1 := by simpa using (hF f.property).1
    have hu (f : F) := unit f.val (hn f) (p f) (hp f) (he f)
    let φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) :=
      fun f => ⟨p f, extreme h _ (hu f)⟩
    have hi : Function.Injective φ := by
      intro f g e
      have ep : p f = p g := congrArg Subtype.val e
      exact Subtype.ext (hs _ (hu f) _ _ (hn f) (hn g) (he f) (ep.symm ▸ he g))
    exact ⟨⟨φ, hi⟩, fun hnc hc => hnc hi.countable⟩
  · intro H _ _
    have h : IsStrictlyConvexBall H := by
      intro x y hx hy hn
      have hp := parallelogram_law_with_norm ℝ x y
      rw [hx, hy] at hp
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
    refine ⟨h, fun y hy => ⟨extreme h y hy, ?_⟩⟩
    intro x hx
    constructor
    · intro he
      have hl : ‖x‖ ≤ 1 := by simpa using hx
      have hd := norm_sub_sq_real y x
      rw [hy, he] at hd
      apply Eq.symm
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg x]
    · rintro rfl
      rw [real_inner_self_eq_norm_sq, hy, one_pow]
  · refine ⟨ContinuousLinearMap.norm_fst_le .., by simp [Prod.norm_def], rfl, ?_⟩
    intro h
    have e : ((1 : ℝ), (1 : ℝ)) = (1, 0) :=
      h.2 (x₁ := (1, 1)) (x₂ := (1, -1)) (by simp [Prod.norm_def])
        (by simp [Prod.norm_def]) (by
          refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
          ext <;> norm_num)
    norm_num at e
