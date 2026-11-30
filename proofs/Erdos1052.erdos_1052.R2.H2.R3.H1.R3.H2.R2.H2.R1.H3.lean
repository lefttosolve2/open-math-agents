import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H3 := by
  intro S r p q hr hp hq hq7 hqp hpr hdiv hS hreach
  have hstep : ∃ x : ℕ, x.Prime ∧ 3 ≤ x ∧ x ≤ p ∧ q ∣ 1 + x := by
    induction hreach with
    | refl => omega
    | @tail b c hpb hbc ih =>
      have hb_le : b ≤ p := by
        clear hbc ih
        induction hpb with
        | refl => exact le_rfl
        | @tail u v _ huv ih2 => exact le_trans (le_of_lt huv.2.1) ih2
      by_cases hpb_eq : p = b
      · subst hpb_eq
        exact ⟨p, hp, by omega, le_rfl, hbc.2.2⟩
      · have hbS : b ∈ S := by
          cases hpb with
          | refl => exact absurd rfl hpb_eq
          | tail _ huv => exact huv.1
        exact ⟨b, (hS b hbS).1, (hS b hbS).2, hb_le, hbc.2.2⟩
  obtain ⟨x, hxP, hx3, hxp, hqx⟩ := hstep
  have h2x : 2 ∣ 1 + x := by
    obtain ⟨k, hk⟩ := hxP.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have h2q : 2 * q ≤ 1 + p := le_trans (Nat.le_of_dvd (by omega) (hcop2q.mul_dvd_of_dvd_of_dvd h2x hqx)) (by omega)
  have hp13 : 13 ≤ p := by omega
  have h2r : 2 ∣ 1 + r := by
    obtain ⟨k, hk⟩ := hr.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
  have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h2p : 2 * p ≤ 1 + r := Nat.le_of_dvd (by omega) (hcop2p.mul_dvd_of_dvd_of_dvd h2r hdiv)
  have hr29 : 29 ≤ r := by
    by_contra hlt
    have : 25 ≤ r := by omega
    have : r ≤ 28 := by omega
    interval_cases r <;> norm_num at hr
  exact ⟨h2q, hp13, h2p, hr29⟩
