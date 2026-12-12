import OMAStatements.S_mse_2197020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2197020.main := by
  intro f hf h0 h1
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc 0 1) := hf.sub continuousOn_id
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg
    (show (0 : ℝ) ∈ Set.Icc (f 1 - 1) (f 0 - 0) by rw [h0, h1]; norm_num)
  have hfc : f c = c := by
    have h := hgc
    simp only [sub_eq_zero] at h
    exact h
  refine ⟨c, ⟨?_, ?_⟩, hfc⟩
  · rcases hc.1.eq_or_lt with h | h
    · rw [← h, h0] at hfc
      norm_num at hfc
    · exact h
  · rcases hc.2.eq_or_lt with h | h
    · rw [h, h1] at hfc
      norm_num at hfc
    · exact h
