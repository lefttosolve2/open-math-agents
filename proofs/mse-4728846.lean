import OMAStatements.S_mse_4728846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4728846.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.add_mod, ih]
    have h12 : 12 ∣ Nat.factorial (k + 1) :=
      Nat.dvd_trans (by decide : 12 ∣ Nat.factorial 4) (Nat.factorial_dvd_factorial (by omega))
    obtain ⟨c, hc⟩ := h12
    rw [hc]
    omega
