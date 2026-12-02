import OMAStatements.S_mo_333367
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333367.main) := by
  rintro ⟨c, hc, h⟩
  have h1 := h 1 Nat.one_pos (fun _ => 1) (fun _ => Or.inl rfl)
  have htrig : ∀ θ : ℝ, OMA.S_mo_333367.trig 1 (fun _ => 1) θ = 1 := by
    intro θ
    simp [OMA.S_mo_333367.trig]
  have hl4 : OMA.S_mo_333367.l4norm 1 (fun _ => 1) = 1 := by
    simp [OMA.S_mo_333367.l4norm, htrig, Real.pi_ne_zero]
  linarith
