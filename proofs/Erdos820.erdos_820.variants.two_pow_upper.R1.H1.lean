import OMAReductions.R_Erdos820_erdos_820_variants_two_pow_upper_R1
import Mathlib

-- Proof of Erdos820.erdos_820.variants.two_pow_upper.R1.H1
-- Credit: @DiscoCharlie

open Filter Erdos820

namespace OMA.P_Erdos820_erdos_820_variants_two_pow_upper_R1_H1

private lemma K_spec_ge_two {n : ℕ} (hn : 2 ≤ n) :
    3 ≤ K n ∧ K n ≤ 2 ^ n - 1 ∧ Nat.Coprime ((K n) ^ n - 1) (2 ^ n - 1) := by
  have h4 : 4 ≤ 2 ^ n :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hwit : 2 ≤ 2 ^ n - 1 ∧ Nat.Coprime ((2 ^ n - 1) ^ n - 1) (2 ^ n - 1) := by
    refine ⟨by omega, ?_⟩
    have h1 : 1 ≤ (2 ^ n - 1) ^ n := Nat.one_le_pow n _ (by omega)
    exact (Nat.Coprime.coprime_dvd_left (dvd_pow_self _ (by omega))
      ((Nat.coprime_self_sub_right h1).2 (Nat.coprime_one_right _))).symm
  have hne : {k : ℕ | 2 ≤ k ∧ Nat.Coprime (k ^ n - 1) (2 ^ n - 1)}.Nonempty :=
    ⟨2 ^ n - 1, hwit⟩
  have hmem : K n ∈ {k : ℕ | 2 ≤ k ∧ Nat.Coprime (k ^ n - 1) (2 ^ n - 1)} :=
    Nat.sInf_mem hne
  have hle : K n ≤ 2 ^ n - 1 := Nat.sInf_le hwit
  have hne2 : K n ≠ 2 := by
    intro h2
    have hcop := hmem.2
    rw [h2, Nat.coprime_self] at hcop
    omega
  exact ⟨by have := hmem.1; omega, hle, hmem.2⟩

theorem proof : OMA.R_Erdos820_erdos_820_variants_two_pow_upper_R1.H1 := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun ε hε => ?_⟩
    filter_upwards [h ε hε, eventually_ge_atTop 2] with n hn hn2
    obtain ⟨h3, hle, hcop⟩ := K_spec_ge_two hn2
    exact ⟨K n, h3, hle, hn, hcop⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun ε hε => ?_⟩
    filter_upwards [h ε hε] with n hn
    obtain ⟨k, hk3, _, hklt, hcop⟩ := hn
    have hKle : K n ≤ k := Nat.sInf_le ⟨by omega, hcop⟩
    exact lt_of_le_of_lt (Nat.cast_le.mpr hKle) hklt

end OMA.P_Erdos820_erdos_820_variants_two_pow_upper_R1_H1

theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_two_pow_upper_R1.H1 :=
  OMA.P_Erdos820_erdos_820_variants_two_pow_upper_R1_H1.proof
