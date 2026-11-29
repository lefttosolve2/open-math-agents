import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
import Mathlib

/-! For an odd prime `p`, `2 ∣ 1 + p`; if `p % 4 = 3` then `4 ∣ 1 + p`; if `p % 4 = 1` then
`1 + p ≡ 2 (mod 4)`, so its `2`-adic valuation is exactly `1`. -/

namespace MDStep59603H1

theorem two_pow_dvd_iff (m k : ℕ) (hm : m ≠ 0) : 2 ^ k ∣ m ↔ k ≤ m.factorization 2 :=
  Nat.prime_two.pow_dvd_iff_le_factorization hm

end MDStep59603H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp h3
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hne : 1 + p ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have : 2 ^ 1 ∣ 1 + p := by
      rw [pow_one]; omega
    exact (MDStep59603H1.two_pow_dvd_iff _ 1 hne).1 this
  · intro h4
    have : 2 ^ 2 ∣ 1 + p := by
      norm_num; omega
    exact (MDStep59603H1.two_pow_dvd_iff _ 2 hne).1 this
  · intro h4
    have hge : 1 ≤ (1 + p).factorization 2 := by
      have : 2 ^ 1 ∣ 1 + p := by
        rw [pow_one]; omega
      exact (MDStep59603H1.two_pow_dvd_iff _ 1 hne).1 this
    have hlt : ¬ 2 ≤ (1 + p).factorization 2 := by
      intro h
      have := (MDStep59603H1.two_pow_dvd_iff _ 2 hne).2 h
      norm_num at this
      omega
    omega
