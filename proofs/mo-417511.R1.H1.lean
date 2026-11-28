import OMAReductions.R_mo_417511_R1

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Sketch: write n = 2k with k ≥ 2. The bound φ(n) + n / minFac n ≤ n of the reduction gives
-- φ(n) ≤ k. Bertrand's postulate gives a prime p with k < p ≤ 2k; p ≠ 2k since 2k is even
-- and larger than 2, so p < n and φ(p) = p - 1 ≥ k ≥ φ(n).

theorem OMA.solution : OMA.R_mo_417511_R1.H1 := by
  intro n hn he
  obtain ⟨k, rfl⟩ := he
  rw [show k + k = 2 * k by ring] at hn ⊢
  have hmin : (2 * k).minFac = 2 :=
    Nat.minFac_eq_two_iff _ |>.mpr (dvd_mul_right 2 k)
  have hb := OMA.R_mo_417511_R1.totient_add_div_minFac_le (2 * k) (by omega)
  rw [hmin, Nat.mul_div_cancel_left _ (by norm_num)] at hb
  obtain ⟨p, hp, hkp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hne : p ≠ 2 * k := by
    intro h
    rw [h] at hp
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 (dvd_mul_right 2 k))
    omega
  refine ⟨p, by omega, by omega, ?_⟩
  rw [Nat.totient_prime hp]
  omega
