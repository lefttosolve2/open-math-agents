import OMAStatements.S_mse_935006
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_935006.main := by
  intro G _ _ a b ha hb
  have h1 : 11 ∣ Fintype.card G := by
    rw [← ha]
    exact orderOf_dvd_card
  have h2 : 3 ∣ Fintype.card G := by
    rw [← hb]
    exact orderOf_dvd_card
  have h3 : 11 * 3 ∣ Fintype.card G := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h1 h2
  have h4 := Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨1⟩) h3
  omega
