import OMAStatements.S_mse_2692266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2692266.main := by
  intro a b f hf hpos
  rcases (Set.Icc a b).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    rw [he] at hx
    simp at hx
  · obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
    have h0 := hpos x0 hx0
    refine ⟨f x0 / 2, by linarith, fun x hx => ?_⟩
    have hle : f x0 ≤ f x := hmin hx
    linarith
