import OMAStatements.S_mse_3038017
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3038017.main := by
  intro m a hm h4 ha hp
  have hev : Even (m ^ a) := Nat.even_pow.mpr ⟨hm, by omega⟩
  obtain ⟨q, hq⟩ := hev
  obtain ⟨n, hn⟩ := hm
  have hd1 : m - 1 ∣ m ^ a - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow m 1 a
  have hbig : m * m ≤ m ^ a := by
    calc m * m = m ^ 2 := by ring
      _ ≤ m ^ a := Nat.pow_le_pow_right (by omega) ha
  have hmm : 4 * m ≤ m * m := Nat.mul_le_mul_right m h4
  have e : 2 * (m ^ a / 2 + m / 2 - 1) = (m ^ a - 1) + (m - 1) := by omega
  have hd2 : m - 1 ∣ 2 * (m ^ a / 2 + m / 2 - 1) := by
    rw [e]
    exact dvd_add hd1 dvd_rfl
  have hcop : Nat.Coprime (m - 1) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hd3 : m - 1 ∣ m ^ a / 2 + m / 2 - 1 := by
    first
    | exact hcop.dvd_of_dvd_mul_left hd2
    | exact hcop.dvd_of_dvd_mul_right hd2
    | exact hcop.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd2)
    | exact hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd2)
  rcases hp.eq_one_or_self_of_dvd _ hd3 with h | h <;> omega
