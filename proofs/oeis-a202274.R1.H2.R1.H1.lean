import OMAReductions.R_oeis_a202274_R1_H2_R1

-- Step oeis-a202274.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a202274.R1.H2.R1
-- Credit: @edjez
-- Idea: sigma(p^e) = 1 + p + ... + p^e is 1 mod 4 in both cases, while 2^m - 1 is 0, 1 or 3 mod 4,
-- and sigma(p^e) > 1.

namespace OMA.A202274Step

lemma geom_mod_three (p : ℕ) (hp : p % 4 = 3) :
    ∀ t : ℕ, (∑ k ∈ Finset.range (2 * t + 1), p ^ k) % 4 = 1 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : p ^ (2 * t + 1) % 4 = 3 := by
      rw [Nat.pow_mod, hp, pow_succ, pow_mul]
      norm_num [Nat.mul_mod, Nat.pow_mod]
    have h2 : p ^ (2 * t + 2) % 4 = 1 := by
      rw [Nat.pow_mod, hp, show 2 * t + 2 = 2 * (t + 1) by ring, pow_mul]
      norm_num [Nat.pow_mod]
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    omega

lemma geom_mod_one (p : ℕ) (hp : p % 4 = 1) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, p ^ k) % 4 = n % 4 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : p ^ n % 4 = 1 := by
      rw [Nat.pow_mod, hp, one_pow]
      norm_num
    rw [Finset.sum_range_succ]
    omega

lemma two_pow_sub_one_mod (m : ℕ) (hm : 2 ≤ m) : (2 ^ m - 1) % 4 = 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have hpos : 0 < 2 ^ k := by positivity
  omega

end OMA.A202274Step

open OMA.A202274Step in
theorem OMA.solution : OMA.R_oeis_a202274_R1_H2_R1.H1 := by
  intro p e m hp hodd he he4 hcase
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  intro heq
  have hmod : (∑ k ∈ Finset.range (e + 1), p ^ k) % 4 = 1 := by
    rcases hcase with h3 | h0
    · obtain ⟨t, rfl⟩ := he
      have := geom_mod_three p h3 t
      rwa [show t + t = 2 * t by ring]
    · have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
        rcases hodd with ⟨t, rfl⟩; omega
      rcases hp4 with h1 | h3
      · rw [geom_mod_one p h1]; omega
      · obtain ⟨t, rfl⟩ := he
        have := geom_mod_three p h3 t
        rwa [show t + t = 2 * t by ring]
  have hbig : p ≤ ∑ k ∈ Finset.range (e + 1), p ^ k := by
    have := Finset.single_le_sum (f := fun k => p ^ k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show 1 < e + 1 by omega))
    simpa using this
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨t, rfl⟩; omega
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have hle : 2 ^ m - 1 ≤ 1 := by interval_cases m <;> norm_num
    omega
  · have := two_pow_sub_one_mod m hm
    omega
