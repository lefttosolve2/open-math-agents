import OMAStatements.S_mo_37582
import Mathlib

open OMA.S_mo_37582 in
theorem OMA.key37582 : ∀ m < 31, ∀ j < 2 * m + 1,
    s (2 * m) (v (2 * m) j) * Cmax (2 * m) < v (2 * m) j * 2 ^ (2 * m) := by
  decide +kernel

open OMA.S_mo_37582 in
theorem OMA.solution : type_of% @OMA.S_mo_37582.main := by
  intro n hn he j hj
  obtain ⟨m, rfl⟩ := he
  have hm : m < 31 := by simp at hn; omega
  have hj' : j < 2 * m + 1 := by simp at hj; omega
  have hk := OMA.key37582 m hm j (by omega)
  rw [show m + m = 2 * m by ring]
  have hC : 0 < Cmax (2 * m) := by
    have h1 : v (2 * m) 0 ≤ Cmax (2 * m) :=
      Finset.le_sup (f := v (2 * m)) (Finset.mem_range.mpr (by omega))
    have h2 : v (2 * m) 0 = 1 := by
      simp [v, Nat.div_self (Nat.factorial_pos _)]
    omega
  have hCq : (0 : ℚ) < Cmax (2 * m) := by exact_mod_cast hC
  rw [div_mul_eq_mul_div, lt_div_iff₀ hCq]
  exact_mod_cast hk
