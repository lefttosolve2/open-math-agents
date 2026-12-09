import OMAStatements.S_mo_76941
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    by_contra hodd
    have h0 := h (n - 1) (by omega)
    have h1 : (n - 1 + 1) % n = 0 := by rw [Nat.sub_add_cancel hn, Nat.mod_self]
    rw [h1] at h0
    omega
  · intro hev i hi
    by_cases hlt : i + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : i + 1 = n := by omega
      rw [this, Nat.mod_self]; omega
