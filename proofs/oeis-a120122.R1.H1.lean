import OMAReductions.R_oeis_a120122_R1

/-!
# oeis-a120122.R1.H1: 139968 is a fixed point

The digits of 139968 have product 11664 = 2^4 * 3^6 and sum 36; phi(11664) = 3888 and
3888 * 36 = 139968.
-/

theorem OMA.solution : OMA.R_oeis_a120122_R1.H1 := by
  have ht : Nat.totient 11664 = 3888 := by
    rw [show (11664 : ℕ) = 2 ^ 4 * 3 ^ 6 by norm_num,
      Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 4) (3 ^ 6)),
      Nat.totient_prime_pow Nat.prime_two (by norm_num),
      Nat.totient_prime_pow Nat.prime_three (by norm_num)]
    norm_num
  refine ⟨by norm_num, ?_⟩
  unfold OMA.S_oeis_a120122.IsDigitTotientProductFixedPoint
  norm_num [ht]
