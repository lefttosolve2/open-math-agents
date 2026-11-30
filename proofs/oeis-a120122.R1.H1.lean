import OMAReductions.R_oeis_a120122_R1

-- Step oeis-a120122.R1.H1: 139968 is a positive fixed point of the digit equation of OEIS-A120122.
-- Credit: @Bondyboy2001 (the sequence) and the author of the reduction.
-- The digits of 139968 are 8, 6, 9, 9, 3, 1: product 11664 = 2^4 * 3^6, sum 36. phi(2^4) = 2^3 = 8 and
-- phi(3^6) = 2 * 3^5 = 486, so phi(11664) = 3888 and 3888 * 36 = 139968.
-- Nat.totient has no norm_num extension on this pin and its definition runs through Nat.factorization, which
-- the kernel will not unfold, so each totient is computed by totient_mul and totient_prime_pow on the prime
-- power form. Nat.digits is kernel-reducible, so the digit list itself is a decide.

namespace LStep_oeis_a120122_R1_H1

set_option maxRecDepth 16000 in
theorem leaf : OMA.R_oeis_a120122_R1.H1 := by
  refine Set.mem_setOf.mpr ⟨by decide, ?_⟩
  show (139968 : ℕ) = Nat.totient (Nat.digits 10 139968).prod * (Nat.digits 10 139968).sum
  have hd : Nat.digits 10 139968 = [8, 6, 9, 9, 3, 1] := by decide
  have h1 : List.prod [8, 6, 9, 9, 3, 1] = 11664 := by decide
  have h2 : List.sum [8, 6, 9, 9, 3, 1] = 36 := by decide
  have h3 : (11664 : ℕ) = 2 ^ 4 * 3 ^ 6 := by norm_num
  have h4 : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by norm_num
  have t2 : Nat.totient (2 ^ 4) = 8 := by
    rw [Nat.totient_prime_pow Nat.prime_two]
    norm_num
    omega
  have t3 : Nat.totient (3 ^ 6) = 486 := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3)]
    norm_num
    omega
  have cp : Nat.Coprime (2 ^ 4) (3 ^ 6) := by norm_num
  have t4 : Nat.totient 11664 = 3888 := by
    rw [h3, Nat.totient_mul cp, t2, t3]
  norm_num [hd, h1, h2, t4]

end LStep_oeis_a120122_R1_H1

theorem OMA.solution : OMA.R_oeis_a120122_R1.H1 := LStep_oeis_a120122_R1_H1.leaf
