import OMAStatements.S_mse_33863
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_33863.main := by
  have key : ∀ n : ℕ, 4 ≤ n → (∑ i ∈ Finset.Icc 1 n, Nat.factorial i) % 5 = 3 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h5 : 5 ∣ Nat.factorial (k + 1) := Nat.dvd_factorial (by norm_num) (by omega)
      omega
  intro n hn h
  obtain ⟨r, hr⟩ := h
  have h3 := key n hn
  rw [hr, Nat.mul_mod] at h3
  have hr5 : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  rcases hr5 with hh | hh | hh | hh | hh <;> simp [hh] at h3
