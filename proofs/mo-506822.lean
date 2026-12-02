import OMAStatements.S_mo_506822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_506822.main := by
  intro Ψ hΨ
  obtain ⟨t, ht, hcov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun x => Metric.ball x (Ψ x)) (fun x hx => Metric.ball_mem_nhds x (hΨ x hx))
  exact ⟨t, fun x hx => ht x hx, hcov⟩
