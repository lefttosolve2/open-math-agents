import OMAStatements.S_mo_469941
import Mathlib

open OMA.S_mo_469941 

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_469941.main := by
  have key : ∀ p < 200, ∀ L < 29, ∀ M < 6, L ^ 2 + 27 * M ^ 2 = 4 * p → p.Prime → p % 3 = 1 →
      ((∃ x < p, x ^ 3 % p = 3 % p) ↔ 3 ∣ M) := by decide +kernel
  intro p hp hlt h3 L M hLM
  have hL : L < 29 := by nlinarith
  have hM : M < 6 := by nlinarith
  rw [← key p hlt L hL M hM hLM hp h3]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x % p, Nat.mod_lt _ hp.pos, ?_⟩
    rw [← Nat.pow_mod]; exact hx
  · rintro ⟨x, -, hx⟩
    exact ⟨x, hx⟩
