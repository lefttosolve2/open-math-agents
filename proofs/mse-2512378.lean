import OMAStatements.S_mse_2512378
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2512378.main := by
  intro f a b c hf ha hb hac hcb
  obtain ⟨x1, hx1⟩ := (ha.eventually (gt_mem_nhds hac)).exists
  obtain ⟨x2, hx2⟩ := (hb.eventually (lt_mem_nhds hcb)).exists
  obtain ⟨x, _, hx⟩ := intermediate_value_uIcc (a := x1) (b := x2) hf.continuousOn (Set.mem_uIcc.mpr (Or.inl ⟨hx1.le, hx2.le⟩))
  exact ⟨x, hx⟩
