import OMAReductions.R_oeis_a099143_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a099143_R1_H1_R1.H1 := by
  intro k m hk _ hm h1 h2 n1 n2
  have hm2 := hm.two_le
  have step : Nat.factorial m = m * Nat.factorial (m-1) := by
    conv_lhs => rw [show m = (m-1)+1 by omega, Nat.factorial_succ]
    congr 1
    omega
  have key : ∀ j : ℕ, j ∣ Nat.factorial m → ¬ j ∣ Nat.factorial (m-1) → m ∣ j := by
    intro j hj hn
    by_contra h
    have cp : Nat.Coprime j m := (hm.coprime_iff_not_dvd.mpr h).symm
    rw [step] at hj
    exact hn (cp.dvd_of_dvd_mul_left hj)
  have a := key k h1 n1
  have b := key (k+6) h2 n2
  have d : m ∣ 6 := by simpa using Nat.dvd_sub b a
  have hle := Nat.le_of_dvd (Nat.factorial_pos m) h2
  have hm6 : m ≤ 6 := Nat.le_of_dvd (by norm_num) d
  interval_cases m
  · rw [show Nat.factorial 2 = 2 from rfl] at hle
    omega
  · rw [show Nat.factorial 3 = 6 from rfl] at hle
    omega
  · norm_num at hm
  · omega
  · norm_num at hm
