import OMAStatements.S_mse_568244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_568244.main := by
  intro f hanti hc
  have hg : Continuous (fun x => f x - x) := hc.sub continuous_id
  obtain ⟨a, ha0, hafa⟩ : ∃ a : ℝ, a ≤ 0 ∧ a ≤ f 0 := ⟨min (f 0) 0, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨b, hb0, hbfb⟩ : ∃ b : ℝ, 0 ≤ b ∧ f 0 ≤ b := ⟨max (f 0) 0, le_max_right _ _, le_max_left _ _⟩
  have hga : 0 ≤ f a - a := by
    have := hanti ha0
    linarith
  have hgb : f b - b ≤ 0 := by
    have := hanti hb0
    linarith
  have hab : a ≤ b := le_trans ha0 hb0
  obtain ⟨c, _, hc0⟩ := intermediate_value_Icc' hab hg.continuousOn ⟨hgb, hga⟩
  have hfc : f c = c := by
    have h0 : f c - c = 0 := hc0
    linarith
  refine ⟨c, hfc, ?_⟩
  intro d hd
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti h.le
    linarith
  · have := hanti h.le
    linarith
