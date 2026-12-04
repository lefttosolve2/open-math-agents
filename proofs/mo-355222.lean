import OMAStatements.S_mo_355222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  intro x hx
  obtain ⟨C, hC⟩ := hx
  obtain ⟨a, -, φ, hφ, h⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc (-C) C) (fun n => abs_le.1 (hC n))
  exact ⟨a, φ, hφ, h⟩
