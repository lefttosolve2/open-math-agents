import OMAStatements.S_mse_784491
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_784491.main := by
  intro x y h
  constructor
  · intro hx
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hx
    have h2 : Filter.Tendsto y Filter.atTop (nhds (L - 0)) := (hL.sub h).congr (fun n => by ring)
    exact h2.cauchySeq
  · intro hy
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hy
    have h2 : Filter.Tendsto x Filter.atTop (nhds (L + 0)) := (hL.add h).congr (fun n => by ring)
    exact h2.cauchySeq
