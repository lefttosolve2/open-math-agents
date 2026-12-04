import OMAStatements.S_mse_942094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_942094.main := by
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h0 := h1.two_le
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
    · have := h1.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    · have := h3.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    · have := h2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by omega))
      omega
  · rintro rfl
    norm_num
