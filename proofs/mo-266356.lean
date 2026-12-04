import OMAStatements.S_mo_266356
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, fun v => ?_⟩
  obtain ⟨e1, ⟨hi1, hc1⟩, hu1⟩ := h v 1
  obtain ⟨e2, ⟨hi2, hc2⟩, hu2⟩ := h v 2
  have key : ∀ c : Fin 3, c ≠ 0 → c = 1 ∨ c = 2 := by decide
  refine ⟨e1, e2, fun h12 => ?_, hi1, hi2, fun e => ⟨fun ⟨hie, hce⟩ => ?_, fun he => ?_⟩⟩
  · rw [h12, hc2] at hc1; exact absurd hc1 (by decide)
  · rcases key _ hce with h1 | h1
    · left; exact hu1 e ⟨hie, h1⟩
    · right; exact hu2 e ⟨hie, h1⟩
  · rcases he with rfl | rfl
    · exact ⟨hi1, by rw [hc1]; decide⟩
    · exact ⟨hi2, by rw [hc2]; decide⟩
