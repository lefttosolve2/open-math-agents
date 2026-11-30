import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R2

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R2.H1 := by
  intro p k n i hkp hik hkn hdvd
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  obtain ⟨⟨hj1, hj2⟩, hj3⟩ := hj
  refine ⟨⟨hj1, by omega⟩, ?_⟩
  have hp : 0 < p := by omega
  have hpj : p ∣ p ^ j := dvd_pow_self p (by omega)
  have hPpos : 0 < p ^ j := pow_pos hp j
  have hr : p ∣ (n - i) % p ^ j := (Nat.dvd_mod_iff hpj).mpr hdvd
  obtain ⟨s, hs⟩ := hr
  obtain ⟨u, hu⟩ := hpj
  have hlt : (n - i) % p ^ j < p ^ j := Nat.mod_lt _ hPpos
  have hsu : s < u := by
    rw [hs, hu] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hle : (n - i) % p ^ j + p ≤ p ^ j := by
    rw [hs, hu]
    calc p * s + p = p * (s + 1) := by ring
      _ ≤ p * u := Nat.mul_le_mul_left p hsu
  have hmod : n % p ^ j = (n - i) % p ^ j + i := by
    have e : n = (n - i) + i := by omega
    conv_lhs => rw [e]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show i < p ^ j by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  calc p ^ j ≤ 2 * ((n - i) % p ^ j) := hj3
    _ ≤ 2 * ((n - i) % p ^ j + i) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
