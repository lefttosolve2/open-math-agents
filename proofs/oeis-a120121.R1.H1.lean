import OMAReductions.R_oeis_a120121_R1

-- Step oeis-a120121.R1.H1: 139968 is a positive digit-totient fixed point (A120121, Firoozbakht's
-- conjecture that it is the largest). Credit: @Bondyboy2001 (the sequence) and the reduction author.
-- The decimal digits of 139968 are 8, 6, 9, 9, 3, 1, whose product is 11664 = 2^4 * 3^6 and whose sum is
-- 36 = 2^2 * 3^2, so the argument of phi is 419904 = 2^6 * 3^8, and phi(2^6) = 2^5, phi(3^8) = 2 * 3^7
-- give phi(419904) = 32 * 4374 = 139968. This pin has no norm_num extension for Nat.totient and its
-- definition runs through Nat.factorization, which the kernel will not unfold, so the totient is computed
-- by totient_mul and totient_prime_pow on the prime power form. The digits are kernel reduction.

namespace LStep_oeis_a120121_R1_H1

set_option maxRecDepth 16000 in
theorem leaf : OMA.R_oeis_a120121_R1.H1 := by
  refine Set.mem_setOf.mpr ⟨by decide, ?_⟩
  show (139968 : ℕ) = Nat.totient ((Nat.digits 10 139968).prod * (Nat.digits 10 139968).sum)
  have hd : Nat.digits 10 139968 = [8, 6, 9, 9, 3, 1] := by decide
  rw [hd]
  have h1 : List.prod [8, 6, 9, 9, 3, 1] = 11664 := by decide
  have h2 : List.sum [8, 6, 9, 9, 3, 1] = 36 := by decide
  rw [h1, h2]
  have h3 : (11664 : ℕ) * 36 = 2 ^ 6 * 3 ^ 8 := by norm_num
  have h4 : Nat.totient (2 ^ 6) = 32 := by
    rw [Nat.totient_prime_pow Nat.prime_two]
    norm_num
    omega
  have h5 : Nat.totient (3 ^ 8) = 4374 := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3)]
    norm_num
    omega
  rw [h3, Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 6) (3 ^ 8)), h4, h5]

end LStep_oeis_a120121_R1_H1

theorem OMA.solution : OMA.R_oeis_a120121_R1.H1 := LStep_oeis_a120121_R1_H1.leaf
