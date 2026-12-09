import OMAStatements.S_mse_3178253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3178253.main := by
  intro a b f _ hf _ x y hx hy hne h1 h2
  have key : ∀ x y : ℝ, x < y → x ∈ Set.Icc a b → y ∈ Set.Icc a b → f x = y → f y = x →
      ∃ c ∈ Set.Ioo x y, f c = c := by
    intro x y hxy hx hy h1 h2
    have hc : ContinuousOn (fun t => f t - t) (Set.Icc x y) :=
      (hf.mono (Set.Icc_subset_Icc hx.1 hy.2)).sub continuousOn_id
    have hmem : (0 : ℝ) ∈ Set.Ioo ((fun t => f t - t) y) ((fun t => f t - t) x) := by
      constructor
      · show f y - y < 0
        rw [h2]
        linarith
      · show 0 < f x - x
        rw [h1]
        linarith
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo' hxy.le hc hmem
    have hc3 : f c - c = 0 := hc2
    exact ⟨c, hc1, by linarith⟩
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact key x y h hx hy h1 h2
  · rw [min_eq_right h.le, max_eq_left h.le]
    exact key y x h hy hx h2 h1
