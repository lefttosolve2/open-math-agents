import OMAStatements.S_mse_2655101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2655101.main := by
  intro n h2 h5
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact h2 (dvd_zero 2))
  have hc10 : Nat.Coprime 10 n := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num]
    exact Nat.Coprime.mul ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5)
  have hc : Nat.Coprime 10 (9 * n) := Nat.Coprime.mul_right (by norm_num) hc10
  refine ⟨Nat.totient (9 * n), Nat.totient_pos.mpr (by omega), ?_⟩
  have h := Nat.ModEq.pow_totient hc
  have hd : 9 * n ∣ 10 ^ Nat.totient (9 * n) - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp h.symm
  obtain ⟨c, hc'⟩ := hd
  rw [hc', show 9 * n * c = 9 * (n * c) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  exact dvd_mul_right n c
