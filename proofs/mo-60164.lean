import OMAStatements.S_mo_60164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hmaps
  have hg : ContinuousOn (fun x => x - f x) (Set.Icc 0 1) := continuousOn_id.sub hf
  have h0 : 0 ≤ f 0 := (hmaps (Set.left_mem_Icc.2 zero_le_one)).1
  have h1 : f 1 ≤ 1 := (hmaps (Set.right_mem_Icc.2 zero_le_one)).2
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x => x - f x) 0) ((fun x => x - f x) 1) :=
    ⟨show 0 - f 0 ≤ 0 by linarith, show 0 ≤ 1 - f 1 by linarith⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg hmem
  refine ⟨x, hx, ?_⟩
  have hx1 : x - f x = 0 := hx0
  linarith
