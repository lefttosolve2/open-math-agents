import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R1
-- Credit: @stephentaylor-com
--
-- Proof. A prime r of 2^a + 1 divides n / 2^a, hence n, so r is a prime factor of n; it is odd
-- because 2^a + 1 is odd for a ≥ 1. Also 2^a + 1 ≥ 2 + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1.H2 := by
  intro n hn ha hdvd
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
  refine ⟨?_, ?_⟩
  · intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by
      rintro rfl
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hrd
      omega
    have hrn : r ∣ n := hrd.trans (hdvd.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd))
    exact Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩⟩
  · have : 2 ≤ 2 ^ padicValNat 2 n := Nat.le_of_dvd (by positivity) h2
    omega
