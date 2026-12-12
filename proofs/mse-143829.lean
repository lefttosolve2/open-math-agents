import OMAStatements.S_mse_143829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_143829.main := by
  constructor
  · intro p h0 h2 h6 h8 hne
    have hp := h0.two_le
    have m2 : p % 2 = 1 := by
      by_contra hc
      rcases h2.eq_one_or_self_of_dvd 2 (by omega) with h | h <;> omega
    have m3 : p % 3 = 2 := by
      by_contra hc
      have : p % 3 = 0 ∨ p % 3 = 1 := by omega
      rcases this with hc | hc
      · rcases h6.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega
      · rcases h2.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega
    have m5 : p % 5 = 1 := by
      by_contra hc
      have : p % 5 = 0 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
      rcases this with hc | hc | hc | hc
      · rcases h0.eq_one_or_self_of_dvd 5 (by omega) with h | h <;> omega
      · rcases h8.eq_one_or_self_of_dvd 5 (by omega) with h | h <;> omega
      · rcases h2.eq_one_or_self_of_dvd 5 (by omega) with h | h <;> omega
      · rcases h6.eq_one_or_self_of_dvd 5 (by omega) with h | h <;> omega
    omega
  · intro d k hd
    have a := hd 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b := hd 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := hd 1481 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 : d ∣ 101 - 11 := (Nat.modEq_iff_dvd' (by norm_num)).mp (a.trans b.symm)
    have h2 : d ∣ 1481 - 11 := (Nat.modEq_iff_dvd' (by norm_num)).mp (a.trans c.symm)
    have h3 := Nat.dvd_gcd h1 h2
    norm_num at h3
    exact h3
