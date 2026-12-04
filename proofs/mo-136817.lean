import OMAStatements.S_mo_136817
import Mathlib

/-!
Take `f (x, y) = |x - y| + (x + y) / 2`, a convex function. On a horizontal or vertical line
through `(t, t)` it exceeds `f (t, t) = t` by `|d| + d / 2 > 0`, where `d ≠ 0` is the
displacement, and `f (0, 0) = 0 < t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_136817.main := by
  refine ⟨fun p => |p.1 - p.2| + (p.1 + p.2) / 2,
    ⟨(convex_Icc 0 1).prod (convex_Icc 0 1), ?_⟩, ?_⟩
  · rintro ⟨x1, x2⟩ - ⟨y1, y2⟩ - a b ha hb -
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have h1 : |a * x1 + b * y1 - (a * x2 + b * y2)| ≤ a * |x1 - x2| + b * |y1 - y2| := by
      have e : a * x1 + b * y1 - (a * x2 + b * y2) = a * (x1 - x2) + b * (y1 - y2) := by ring
      rw [e]
      calc |a * (x1 - x2) + b * (y1 - y2)| ≤ |a * (x1 - x2)| + |b * (y1 - y2)| :=
            abs_add_le _ _
        _ = a * |x1 - x2| + b * |y1 - y2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  · intro t ht0 _
    refine ⟨fun u _ hu => ?_, fun v _ hv => ?_, ?_⟩
    · show |t - t| + (t + t) / 2 < |u - t| + (u + t) / 2
      rw [sub_self, abs_zero]
      rcases lt_or_gt_of_ne hu with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    · show |t - t| + (t + t) / 2 < |t - v| + (t + v) / 2
      rw [sub_self, abs_zero]
      rcases lt_or_gt_of_ne hv with h | h
      · rw [abs_of_pos (by linarith)]
        linarith
      · rw [abs_of_neg (by linarith)]
        linarith
    · show |(0 : ℝ) - 0| + (0 + 0) / 2 < |t - t| + (t + t) / 2
      rw [sub_self, sub_self, abs_zero]
      linarith
