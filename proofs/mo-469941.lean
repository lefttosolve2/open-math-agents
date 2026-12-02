import OMAStatements.S_mo_469941
import Mathlib

/-!
Proof for mo-469941: a finite check. `L² + 27M² = 4p < 800` bounds `L < 29` and `M < 6`, a cube
root of `3` modulo `p` can be taken below `p`, and the resulting finite statement is decided.
-/

namespace OMA.P_mo_469941

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem check : ∀ p : ℕ, p < 200 → ∀ L : ℕ, L < 29 → ∀ M : ℕ, M < 6 →
    L ^ 2 + 27 * M ^ 2 = 4 * p → p % 3 = 1 →
    p.minFac = p → ((∃ x : Fin p, (x : ℕ) ^ 3 % p = 3 % p) ↔ M % 3 = 0) := by
  decide +kernel

end OMA.P_mo_469941

open OMA.P_mo_469941 in
theorem OMA.solution : type_of% @OMA.S_mo_469941.main := by
  intro p hp h200 h3 L M hLM
  have hL : L < 29 := by nlinarith
  have hM : M < 6 := by nlinarith
  have key := check p h200 L hL M hM hLM h3 (Nat.prime_def_minFac.1 hp).2
  rw [Nat.dvd_iff_mod_eq_zero, ← key]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨⟨x % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
    show (x % p) ^ 3 % p = 3 % p
    rw [← Nat.pow_mod]; exact hx
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩
