import OMAReductions.R_Oppermann_oppermann_conjecture_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1.H1 := by
  intro h x hx
  obtain ⟨⟨d, hd1, hdm, -, hp⟩, ⟨e, he1, hem, -, hq⟩⟩ := h (x - 1) (by omega)
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp hq hdm hem
  refine ⟨⟨y * (y + 1) + d, ?_, hp⟩, ⟨(y + 1) ^ 2 + e, ?_, hq⟩⟩
  · rw [Finset.mem_Ioo, Nat.add_sub_cancel]
    constructor <;> nlinarith
  · rw [Finset.mem_Ioo]
    constructor <;> nlinarith
