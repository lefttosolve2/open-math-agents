import OMAReductions.R_OeisA83753_conjecture_R1_H3_R1

open OeisA83753

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H3_R1.H2 := by
  rintro x e hx ⟨q, rfl⟩ hxmax _ hlo hhi _
  have checked : ∀ m : Fin 21, ∀ k : Fin 42, 0 < m.val → 20 ≤ k.val →
      ¬ IsDecimalPalindrome ((11 * m.val) ^ k.val) := by
    decide +kernel
  exact checked ⟨q, by omega⟩ ⟨e, by omega⟩ (show 0 < q by omega) (show 20 ≤ e by omega)
