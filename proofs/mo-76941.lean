import OMAStatements.S_mo_76941
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    by_contra hodd
    have h1 := h (n - 1) (by omega)
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self] at h1
    omega
  · intro he i hi
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : i + 1 = n := by omega
      rw [this, Nat.mod_self]; omega
