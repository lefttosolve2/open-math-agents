import OMAStatements.S_mse_314176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_314176.main := by
  intro G _ H₁ H₂ h
  by_contra hc
  push_neg at hc
  obtain ⟨a, ha⟩ : ∃ a, a ∉ H₁ := by
    by_contra hne
    push_neg at hne
    exact hc.1 (eq_top_iff.mpr (fun x _ => hne x))
  obtain ⟨b, hb⟩ : ∃ b, b ∉ H₂ := by
    by_contra hne
    push_neg at hne
    exact hc.2 (eq_top_iff.mpr (fun x _ => hne x))
  have ha2 : a ∈ H₂ := (h a).resolve_left ha
  have hb1 : b ∈ H₁ := (h b).resolve_right hb
  rcases h (a * b) with hab | hab
  · apply ha
    have := H₁.mul_mem hab (H₁.inv_mem hb1)
    simpa using this
  · apply hb
    have := H₂.mul_mem (H₂.inv_mem ha2) hab
    simpa using this
