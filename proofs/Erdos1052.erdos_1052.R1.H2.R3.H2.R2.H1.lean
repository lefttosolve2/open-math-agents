import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2

/-! Modulo 3, `p ^ e` is `(p % 3) ^ e`; powers of 2 alternate 1, 2, so `1 + p ^ e` is
`0` mod 3 exactly when `p % 3 = 2` and `e` is odd, and `2` mod 3 in the other listed cases. -/

namespace OMA.Erdos1052R1H2R3H2R2H1

lemma pow_mod_three (p e : ℕ) : p ^ e % 3 = (p % 3) ^ e % 3 := Nat.pow_mod p e 3

lemma two_pow_even (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]; norm_num

lemma two_pow_odd (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, two_pow_even]

end OMA.Erdos1052R1H2R3H2R2H1

open OMA.Erdos1052R1H2R3H2R2H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H1 := by
  intro p e
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, ⟨k, rfl⟩⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_mod_three, hp, two_pow_odd]
  · intro h hd
    have h0 := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, pow_mod_three] at h0
    rcases h with hp | ⟨hp, ⟨k, rfl⟩⟩
    · rw [hp, one_pow] at h0; norm_num at h0
    · rw [hp, show k + k = 2 * k by ring, two_pow_even] at h0; norm_num at h0
