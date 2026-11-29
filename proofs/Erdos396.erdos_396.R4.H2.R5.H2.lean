import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5

-- Credit: @Oceanswave
/-! Factorial-power alignment and non-divisible shift vanishing (`Erdos396.erdos_396.R4.H2.R5.H2`). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5.H2 := by
  intro k m hm
  dsimp only
  have hfac : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial (k + 2)
  have hpow : (k + 2).factorial ≤ (k + 2).factorial ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) _
  have hmul : (k + 2).factorial ^ (k + 1) ≤ m * (k + 2).factorial ^ (k + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hkn : k < m * (k + 2).factorial ^ (k + 1) - 1 := by omega
  refine ⟨hkn, ?_, ?_⟩
  · intro p hp hpk
    have hsucc : m * (k + 2).factorial ^ (k + 1) - 1 + 1 = m * (k + 2).factorial ^ (k + 1) := by omega
    rw [hsucc]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr (by omega)) (k + 1)) m
  · intro p i _ _ _ hndvd
    exact Nat.factorization_eq_zero_of_not_dvd hndvd
