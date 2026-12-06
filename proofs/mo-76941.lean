import OMAStatements.S_mo_76941
import Mathlib.Tactic

/-!
# Proof for MO 76941 (Red-black ordering on a periodic grid)

For `0 < n`, parity alternates along the wrap-around edge `(n - 1, 0)` iff `(n - 1) % 2 ≠ 0`,
which holds iff `n % 2 = 0`.
-/

/-- Proves `OMA.S_mo_76941.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    have hw := h (n - 1) (by omega)
    have hwrap : (n - 1 + 1) % n = 0 := by
      rw [Nat.sub_add_cancel hn, Nat.mod_self]
    rw [hwrap] at hw
    omega
  · intro heven i hi
    by_cases hwrap : i + 1 = n
    · rw [hwrap, Nat.mod_self]
      omega
    · have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      omega
