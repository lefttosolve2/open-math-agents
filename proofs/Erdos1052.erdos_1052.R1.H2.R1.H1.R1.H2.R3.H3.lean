import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Even exponent: z^2 = 1 mod 4 for odd z, so 1 + z^e = 2 mod 4 and its 2-adic valuation is 1 <= v2(1+z).
-- Odd exponent 2k+1: by induction 1 + z^(2k+1) = (1+z) m with m odd (m' = z^2 m + 1 - z), so the valuations agree.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H3_Proof

theorem odd_case (z : ℕ) (hz : Odd z) : ∀ k : ℕ, ∃ m, Odd m ∧ 1 + z ^ (2 * k + 1) = (1 + z) * m := by
  intro k
  induction k with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ k ih =>
    obtain ⟨m, hm, hE⟩ := ih
    have hle : z ≤ z ^ 2 * m + 1 := by
      have h1 : z ≤ z ^ 2 := Nat.le_self_pow two_ne_zero z
      have h2 : z ^ 2 ≤ z ^ 2 * m := Nat.le_mul_of_pos_right _ hm.pos
      omega
    have hodd : Odd (z ^ 2 * m) := (hz.pow).mul hm
    obtain ⟨r, hr⟩ := hodd
    obtain ⟨s, hs⟩ := hz
    refine ⟨z ^ 2 * m + 1 - z, ⟨r - s, by omega⟩, ?_⟩
    zify [hle] at hE ⊢
    linear_combination ((z : ℤ) ^ 2) * hE

theorem h3 : ∀ z e : ℕ, Odd z → (1 + z ^ e).factorization 2 ≤ (1 + z).factorization 2 := by
  intro z e hz
  have hz1 : (1 + z) ≠ 0 := by omega
  have hev : 2 ∣ 1 + z := by obtain ⟨k, rfl⟩ := hz; exact ⟨k + 1, by ring⟩
  have h1 : 1 ≤ (1 + z).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hz1).mp hev
  rcases Nat.even_or_odd e with he | he
  · obtain ⟨k, rfl⟩ := he
    have hz4 : z % 4 = 1 ∨ z % 4 = 3 := by obtain ⟨j, rfl⟩ := hz; omega
    have hz2 : z ^ 2 % 4 = 1 := by
      rcases hz4 with h | h <;> simp [Nat.pow_mod, h]
    have hmod : (1 + z ^ (k + k)) % 4 = 2 := by
      have : z ^ (k + k) % 4 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod, hz2, one_pow]
        norm_num
      omega
    have hne : 1 + z ^ (k + k) ≠ 0 := by positivity
    by_contra hc
    push Not at hc
    have h4 : 2 ^ 2 ∣ 1 + z ^ (k + k) :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr (by omega)
    omega
  · obtain ⟨k, rfl⟩ := he
    obtain ⟨m, hm, hE⟩ := odd_case z hz k
    have hm0 : m ≠ 0 := by rintro rfl; exact absurd hm (by decide)
    have hnd : ¬ 2 ∣ m := by
      rintro ⟨t, ht⟩
      obtain ⟨u, hu⟩ := hm
      omega
    rw [hE, Nat.factorization_mul hz1 hm0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd]
    simp

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H3_Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H3
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H3_Proof.h3
