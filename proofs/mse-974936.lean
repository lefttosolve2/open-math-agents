import OMAStatements.S_mse_974936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_974936.main := by
  intro f hf hmap
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc (0 : ℝ) 1) := hf.sub continuousOn_id
  have h0 := (hmap 0 ⟨le_refl _, zero_le_one⟩).1
  have h1 := (hmap 1 ⟨zero_le_one, le_refl _⟩).2
  have := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x => f x - x) 1) ((fun x => f x - x) 0) := by
    constructor <;> simp <;> linarith
  obtain ⟨x, hx, hfx⟩ := this hmem
  exact ⟨x, hx, by simp at hfx; linarith⟩
