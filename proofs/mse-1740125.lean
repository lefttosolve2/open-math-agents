import OMAStatements.S_mse_1740125
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1740125.main := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    have h0 := h1.two_le
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
    · have := h1.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    · have := h2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    · have := h3.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by omega))
      omega
  · rintro rfl
    norm_num
