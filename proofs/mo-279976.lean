import OMAStatements.S_mo_279976
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279976.main := by
  refine ⟨fun e => e.diam_univ, ?_⟩
  intro a b c d hab hcd
  refine ⟨?_, Real.diam_Ioo hab.le, Real.diam_Ioo hcd.le, fun h h' => h (by rw [Real.diam_Ioo hab.le, Real.diam_Ioo hcd.le] at h'; exact h')⟩
  intro x hx y hy
  refine ⟨min (min (x - a) (b - x)) (min (y - c) (d - y)), ?_, ?_, ?_, (IsometryEquiv.addRight (y - x)).isometry, ?_⟩
  · have := hx.1; have := hx.2; have := hy.1; have := hy.2
    simp only [lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro z hz
    rw [Real.ball_eq_Ioo] at hz
    have h1 := min_le_left (min (x - a) (b - x)) (min (y - c) (d - y))
    have h2 := min_le_left (x - a) (b - x)
    have h3 := min_le_right (x - a) (b - x)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · intro z hz
    rw [Real.ball_eq_Ioo] at hz
    have h1 := min_le_right (min (x - a) (b - x)) (min (y - c) (d - y))
    have h2 := min_le_left (y - c) (d - y)
    have h3 := min_le_right (y - c) (d - y)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo, Set.image_add_const_Ioo]
    congr 1 <;> ring
