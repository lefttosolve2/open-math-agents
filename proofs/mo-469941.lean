import OMAStatements.S_mo_469941

namespace OMA.X_mo_469941

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fin : ∀ L < 29, ∀ M < 6, (L ^ 2 + 27 * M ^ 2) % 4 = 0 → (L ^ 2 + 27 * M ^ 2) / 4 < 200 →
    (L ^ 2 + 27 * M ^ 2) / 4 % 3 = 1 → (L ^ 2 + 27 * M ^ 2) / 4 ∉ ({1, 49, 91, 133, 169, 196} : Finset ℕ) →
    ((∃ x < (L ^ 2 + 27 * M ^ 2) / 4, x ^ 3 % ((L ^ 2 + 27 * M ^ 2) / 4) = 3) ↔ M % 3 = 0) := by
  decide

theorem ex_iff (p : ℕ) (hp : 3 < p) :
    (∃ x : ℕ, x ^ 3 ≡ 3 [MOD p]) ↔ ∃ x < p, x ^ 3 % p = 3 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x % p, Nat.mod_lt _ (by omega), ?_⟩
    rw [← Nat.pow_mod]; unfold Nat.ModEq at hx; rw [hx]; exact Nat.mod_eq_of_lt hp
  · rintro ⟨x, -, hx⟩
    refine ⟨x, ?_⟩
    unfold Nat.ModEq; rw [hx, Nat.mod_eq_of_lt hp]

end OMA.X_mo_469941

theorem OMA.solution : type_of% @OMA.S_mo_469941.main := by
  intro p hp h200 h3 L M hLM
  have hL : L < 29 := by nlinarith
  have hM : M < 6 := by nlinarith
  have h4 : (L ^ 2 + 27 * M ^ 2) % 4 = 0 := by omega
  have hpe : (L ^ 2 + 27 * M ^ 2) / 4 = p := by omega
  have hp3 : 3 < p := by have := hp.two_le; omega
  have hnot : p ∉ ({1, 49, 91, 133, 169, 196} : Finset ℕ) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp
  have := OMA.X_mo_469941.fin L hL M hM h4 (by omega) (by omega) (by rw [hpe]; exact hnot)
  rw [hpe] at this
  rw [OMA.X_mo_469941.ex_iff p hp3, this, Nat.dvd_iff_mod_eq_zero]
