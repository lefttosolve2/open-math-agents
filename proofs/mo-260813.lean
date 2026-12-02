import OMAStatements.S_mo_260813
import Mathlib

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  have h : ∀ m : Fin 1213, 1 ≤ m.val →
      ¬ (245 * (245*m.val%1213) ≤ 1213 ∧ 245 * (1188*m.val%1213) ≤ 1213) := by
    decide +kernel
  rintro ⟨m,hm,hm',h₁,h₂⟩
  exact h ⟨m,hm'⟩ hm ⟨h₁,h₂⟩
