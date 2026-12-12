import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1
import Mathlib.Tactic
-- Step WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H2.R1.H1: hypothesis H1 of reduction WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H2.R1
-- Credit: @ehsanmok
-- For an odd prime p write m = (p - 1) / 2, so 3^(p-1) - 1 = (3^m - 1)(3^m + 1). The factors differ by 2, so
-- p (> 2) divides at most one of them; p^2 is then coprime to the other and divides the first, which the
-- hypothesis rules out.

theorem OMA.solution : OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1.H1 := by
  intro h p hp64 hW
  have hp : p.Prime := hW.prime
  have hsq : p ^ 2 ∣ 3 ^ (p - 1) - 1 := hW.sq_dvd_pow_sub_one
  obtain ⟨h1, h2⟩ := h p hp64 hp
  have hp2 : 2 < p := lt_of_lt_of_le (by norm_num) hp64
  obtain ⟨m, hm⟩ : ∃ m, m = (p - 1) / 2 := ⟨_, rfl⟩
  rw [← hm] at h1 h2
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h' | h'
    · omega
    · exact h'
  have hpm : p - 1 = 2 * m := by omega
  have sqsub : ∀ y : ℕ, 1 ≤ y → y ^ 2 - 1 = (y - 1) * (y + 1) := by
    intro y hy
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    rw [show (z + 1) ^ 2 = z * (z + 1 + 1) + 1 by ring, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hx : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
  rw [hpm, pow_mul', sqsub _ hx] at hsq
  have hpd : p ∣ (3 ^ m - 1) * (3 ^ m + 1) := (dvd_pow_self p two_ne_zero).trans hsq
  rcases (Nat.Prime.dvd_mul hp).mp hpd with hd | hd
  · apply h1
    have hn : ¬ p ∣ 3 ^ m + 1 := by
      intro hd'
      have h3 : p ∣ (3 ^ m + 1) - (3 ^ m - 1) := Nat.dvd_sub hd' hd
      rw [show 3 ^ m + 1 - (3 ^ m - 1) = 2 by omega] at h3
      have := Nat.le_of_dvd (by norm_num) h3
      omega
    exact (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)).dvd_of_dvd_mul_right hsq
  · apply h2
    have hn : ¬ p ∣ 3 ^ m - 1 := by
      intro hd'
      have h3 : p ∣ (3 ^ m + 1) - (3 ^ m - 1) := Nat.dvd_sub hd hd'
      rw [show 3 ^ m + 1 - (3 ^ m - 1) = 2 by omega] at h3
      have := Nat.le_of_dvd (by norm_num) h3
      omega
    exact (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)).dvd_of_dvd_mul_left hsq
