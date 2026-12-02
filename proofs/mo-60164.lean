import OMAStatements.S_mo_60164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hmap
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc 0 1) := hf.sub continuousOn_id
  have h0 : 0 ≤ f 0 - 0 := by have := (hmap ⟨le_refl 0, zero_le_one⟩).1; linarith
  have h1 : f 1 - 1 ≤ 0 := by have := (hmap ⟨zero_le_one, le_refl 1⟩).2; linarith
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (zero_le_one) hg ⟨h1, h0⟩
  exact ⟨c, hc, by simp at hc0; linarith⟩
