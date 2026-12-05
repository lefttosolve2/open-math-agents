import OMAStatements.S_mo_458927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458927.main := by
  rintro ⟨bound, h0, h⟩
  have h1 : OMA.S_mo_458927.Solves (fun _ _ => Set.univ) {0} (fun _ => (0 : ℝ)) :=
    ⟨by simp, fun t _ => ⟨differentiableAt_const _, Set.mem_univ _⟩⟩
  have h2 : OMA.S_mo_458927.Solves (fun _ _ => Set.univ) {0} (fun t : ℝ => t) :=
    ⟨by simp, fun t _ => ⟨differentiableAt_id, Set.mem_univ _⟩⟩
  have h3 := h _ _ _ _ _ _ h1 h2 1 0 zero_le_one le_rfl (fun x s => by simp)
  simp [h0 1 zero_le_one] at h3
  linarith
