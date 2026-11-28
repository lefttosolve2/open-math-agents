import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H3

Let `z` be odd. If `e` is even, `z ^ e` is an odd square, so `1 + z ^ e ≡ 2 [MOD 4]` and its
`2`-adic valuation is `1 ≤ v₂ (1 + z)`. If `e` is odd, `(1 + z) * ∑_{i<e} (-z)^i = 1 + z ^ e`,
and the sum has an odd number of odd terms, so it is odd and the valuations are equal.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3
-- Credit: @SulkBash

namespace Erdos1052StepR3H3

open Finset

lemma even_geom_iff (z : ℤ) (hz : Odd z) :
    ∀ m : ℕ, Even (∑ i ∈ range m, (-z) ^ i) ↔ Even m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have ho : Odd ((-z) ^ m) := hz.neg.pow
    rw [sum_range_succ, Int.even_add, ih, Nat.even_add_one]
    constructor
    · intro h hm; exact (Int.not_even_iff_odd.mpr ho) (h.mp hm)
    · intro h
      exact ⟨fun hm => absurd hm h, fun he => absurd he (Int.not_even_iff_odd.mpr ho)⟩

lemma one_le_fact_two_of_odd {z : ℕ} (hz : Odd z) : 1 ≤ (1 + z).factorization 2 := by
  have h2 : 2 ∣ 1 + z := by
    obtain ⟨k, rfl⟩ := hz; exact ⟨k + 1, by ring⟩
  exact Nat.prime_two.factorization_pos_of_dvd (by omega) h2

end Erdos1052StepR3H3

open Erdos1052StepR3H3 Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H3 := by
  intro z e hz
  rcases Nat.even_or_odd e with he | he
  · -- even exponent: `1 + z ^ e ≡ 2 [MOD 4]`
    obtain ⟨m, rfl⟩ := he
    have hzm : Odd (z ^ m) := hz.pow
    have hmod : (1 + z ^ (m + m)) % 4 = 2 := by
      rw [← two_mul, pow_mul', Nat.add_mod, Nat.pow_mod]
      obtain ⟨k, hk⟩ := hzm
      rw [hk]
      have : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
    have hle : (1 + z ^ (m + m)).factorization 2 ≤ 1 := by
      by_contra hc
      have h4 : 2 ^ 2 ∣ 1 + z ^ (m + m) :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      omega
    exact hle.trans (one_le_fact_two_of_odd hz)
  · -- odd exponent: `1 + z ^ e = (1 + z) * c` with `c` odd
    obtain ⟨c, hc⟩ : 1 + z ∣ 1 + z ^ e := by
      simpa using he.nat_add_dvd_pow_add_pow 1 z
    have hS : ((1 + z : ℕ) : ℤ) * (∑ i ∈ range e, (-(z : ℤ)) ^ i) = ((1 + z ^ e : ℕ) : ℤ) := by
      have := mul_neg_geom_sum (-(z : ℤ)) e
      rw [he.neg_pow] at this
      push_cast
      linear_combination this
    have hcS : (c : ℤ) = ∑ i ∈ range e, (-(z : ℤ)) ^ i := by
      have h1 : ((1 + z : ℕ) : ℤ) * c = ((1 + z : ℕ) : ℤ) * (∑ i ∈ range e, (-(z : ℤ)) ^ i) := by
        rw [hS, hc]; push_cast; ring
      exact mul_left_cancel₀ (by positivity) h1
    have hcodd : ¬ 2 ∣ c := by
      intro h2
      have hev : Even (c : ℤ) := by
        obtain ⟨k, rfl⟩ := h2; exact ⟨k, by push_cast; ring⟩
      rw [hcS, even_geom_iff (z : ℤ) (by exact_mod_cast hz)] at hev
      exact (Nat.not_even_iff_odd.mpr he) hev
    have hc0 : c ≠ 0 := by rintro rfl; omega
    rw [hc, Nat.factorization_mul (by omega) hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hcodd]
    omega
