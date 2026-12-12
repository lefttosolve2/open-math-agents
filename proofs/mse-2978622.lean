import OMAStatements.S_mse_2978622
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2978622.main := by
  intro f g f' g' a b hab hf hg hfa hd x hx
  obtain ⟨hax, hxb⟩ := hx
  have hH : ∀ y ∈ Set.Icc a x, HasDerivAt (fun t => f t - g t) (f' y - g' y) y := fun y hy =>
    (hf y ⟨hy.1, hy.2.trans hxb.le⟩).sub (hg y ⟨hy.1, hy.2.trans hxb.le⟩)
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t => f t - g t) (fun y => f' y - g' y) hax
    (fun y hy => (hH y hy).continuousAt.continuousWithinAt)
    (fun y hy => hH y (Set.Ioo_subset_Icc_self hy))
  have hceq' : f' c - g' c = (f x - g x - (f a - g a)) / (x - a) := hceq
  have hpos : 0 < f' c - g' c := by
    have := hd c ⟨hc.1, hc.2.trans hxb⟩
    linarith
  rw [hceq', hfa, sub_self, sub_zero, lt_div_iff₀ (by linarith)] at hpos
  linarith
