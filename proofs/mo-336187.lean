import OMAStatements.S_mo_336187

namespace OMA.P_mo_336187

open OMA.S_mo_336187

theorem solution : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
    let B := fun (u v : Fin 2 → ℂ) =>
      u 0 * M 0 0 * v 0 + u 0 * M 0 1 * v 1 +
      u 1 * M 1 0 * v 0 + u 1 * M 1 1 * v 1
    let bracket := fun (u v : Fin 2 → ℂ) => ![0, u 0 * v 1 - u 1 * v 0]
    ((∀ u v, B u v = B v u) ∧ (∀ u v w, B (bracket u v) w = B u (bracket v w))) ↔
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 := by
  intro M
  dsimp only
  constructor
  · rintro ⟨hsym, hinv⟩
    have h1 := hsym ![1, 0] ![0, 1]
    have h2 := hinv ![1, 0] ![0, 1] ![1, 0]
    have h3 := hinv ![1, 0] ![0, 1] ![0, 1]
    simp at h1 h2 h3
    refine ⟨?_, ?_, h3⟩
    · linear_combination (h1 + h2) / 2
    · linear_combination (-h1 + h2) / 2
  · rintro ⟨h01, h10, h11⟩
    refine ⟨fun u v => ?_, fun u v w => ?_⟩ <;> simp [h01, h10, h11] <;> ring

end OMA.P_mo_336187

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := OMA.P_mo_336187.solution
