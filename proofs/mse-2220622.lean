import OMAStatements.S_mse_2220622
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2220622.main := by
  intro n hn h
  by_contra hc
  push_neg at hc
  obtain ⟨hnp, hn1⟩ := hc
  have hpp : (n.minFac).Prime := Nat.minFac_prime (by omega)
  have hpd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmin : ∀ m, 2 ≤ m → m ∣ n → n.minFac ≤ m := fun m hm hmn => Nat.minFac_le_of_dvd hm hmn
  generalize n.minFac = p at hpp hpd hmin
  obtain ⟨d, hd⟩ := hpd
  have hp2 := hpp.two_le
  have hd2 : 2 ≤ d := by
    rcases Nat.lt_or_ge d 2 with h' | h'
    · interval_cases d
      · omega
      · rw [mul_one] at hd
        rw [hd] at hnp
        exact absurd hpp hnp
    · exact h'
  have hpd' : p ≤ d := hmin d hd2 ⟨p, by rw [hd, mul_comm]⟩
  have h1 := h d ⟨p, by rw [hd, mul_comm]⟩
  have h2 : d + 1 ∣ p * (d + 1) := dvd_mul_left _ _
  have e : p * (d + 1) = (n + 1) + (p - 1) := by
    rw [hd, mul_add, mul_one]
    omega
  have h3 : d + 1 ∣ p - 1 := (Nat.dvd_add_right h1).mp (e ▸ h2)
  have h5 := Nat.le_of_dvd (by omega) h3
  omega
