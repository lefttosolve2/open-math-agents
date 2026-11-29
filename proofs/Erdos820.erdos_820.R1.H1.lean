import OMAReductions.R_Erdos820_erdos_820_R1
-- Step Erdos820.erdos_820.R1.H1: hypothesis H1 of reduction Erdos820.erdos_820.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos820_erdos_820_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hNn, hn1, hp⟩ := h (a + 1)
  refine ⟨n, ?_, by omega⟩
  show Erdos820.H n = 3
  rw [Erdos820.H_eq_three_iff]
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  apply Nat.coprime_of_dvd
  intro p pp hd2 hd3
  have hp2 : 2 ≤ p := pp.two_le
  by_cases hp5 : 5 ≤ p
  · have e2 : 2 ^ n % p = 1 := by
      have := (Nat.modEq_iff_dvd' h2).mpr hd2
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] at this
      exact this.symm
    have e3 : 3 ^ n % p = 1 := by
      have := (Nat.modEq_iff_dvd' h3).mpr hd3
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] at this
      exact this.symm
    rcases hp p pp hp5 with h | h <;> contradiction
  · have hp' : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hp' with rfl | rfl | rfl
    · have hdv : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have := Nat.dvd_sub hdv hd2
      rw [Nat.sub_sub_self h2] at this
      norm_num at this
    · have hdv : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
      have := Nat.dvd_sub hdv hd3
      rw [Nat.sub_sub_self h3] at this
      norm_num at this
    · norm_num at pp
