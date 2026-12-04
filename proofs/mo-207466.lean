import OMAStatements.S_mo_207466
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

theorem OMA.solution : type_of% @OMA.S_mo_207466.main := by
  refine ⟨Set.univ, fun _ => (1 : ℝ), contDiff_const, by simp, by simp, ?_, ?_⟩
  · let e : (Set.univ : Set ℝ) ≃ₜ ℝ :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, Set.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    exact ⟨e.trans (Homeomorph.unitBall (E := ℝ))⟩
  · rintro ⟨f, K, hK, _, h⟩
    let x : (Set.univ : Set ℝ) := ⟨2 * K + 1, trivial⟩
    let y : (Set.univ : Set ℝ) := ⟨0, trivial⟩
    have hx := Metric.mem_ball.mp (f x).property
    have hy := Metric.mem_ball.mp (f y).property
    have hdist : dist (f x) (f y) < 2 := by
      change dist (f x : ℝ) (f y : ℝ) < 2
      linarith [dist_triangle_right (f x : ℝ) (f y : ℝ) 0]
    have hbound := (h x y).1.trans_lt (mul_lt_mul_of_pos_left hdist hK)
    change dist (2 * K + 1) (0 : ℝ) < K * 2 at hbound
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hbound
    linarith
