import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1.R2
-- Credit: @brunopjacob

/-! A prime `p ≥ 3` is odd, so `1 + p` is even. If `p` is `3` modulo 4 then 4 divides `1 + p`;
if `p` is `1` modulo 4 then `1 + p` is `2` modulo 4, so 4 does not divide it. The exponent of 2
is read off from `2 ^ k ∣ m ↔ k ≤ (exponent of 2 in m)`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R2.H3 := by
  intro p hp h3
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hne : 1 + p ≠ 0 := by omega
  have key : ∀ k, 2 ^ k ∣ 1 + p ↔ k ≤ (1 + p).factorization 2 :=
    fun k => Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne
  have h1 : 1 ≤ (1 + p).factorization 2 :=
    (key 1).mp (Nat.dvd_of_mod_eq_zero (by omega))
  refine ⟨h1, fun h => (key 2).mp (Nat.dvd_of_mod_eq_zero (by omega)), fun h => ?_⟩
  have h2 : ¬ 2 ≤ (1 + p).factorization 2 := by
    intro hh
    have h4 := Nat.mod_eq_zero_of_dvd ((key 2).mpr hh)
    omega
  omega
