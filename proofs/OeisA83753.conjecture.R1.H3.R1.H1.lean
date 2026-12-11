import OMAReductions.R_OeisA83753_conjecture_R1_H3_R1

open OeisA83753

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H3_R1.H1 := by
  rintro x e hx ⟨q, rfl⟩ hxmax he _
  have checked : ∀ m : Fin 21, ∀ k : Fin 20, 0 < m.val → 5 ≤ k.val →
      ¬ IsDecimalPalindrome ((11 * m.val) ^ k.val) := by
    decide +kernel
  have bounds : 5 ≤ e ∧ e ≤ 19 := by
    rcases he with ⟨_, hlo, hhi⟩ | h | h | h <;> omega
  exact checked ⟨q, by omega⟩ ⟨e, by omega⟩ (show 0 < q by omega) bounds.1
