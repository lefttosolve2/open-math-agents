import OMAReductions.R_oeis_a391602_R1
import Mathlib

/-- `80061344 = 2^5 * 11^2 * 23 * 29 * 31` and `80061345 = 3^3 * 5 * 7^4 * 13 * 19`,
so the primes up to `gpf = 31` miss only `17` and `delta 80061344 = 11 - 10 = 1`. -/
theorem OMA.solution : OMA.R_oeis_a391602_R1.H1 := by
  unfold OMA.R_oeis_a391602_R1.H1 OMA.S_oeis_a391602.delta
  have hL : 80061344 = 2 ^ 5 * 11 ^ 2 * 23 * 29 * 31 := by decide
  have hR : 80061345 = 3 ^ 3 * 5 * 7 ^ 4 * 13 * 19 := by decide
  have p2 : Nat.Prime 2 := by decide
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p29 : Nat.Prime 29 := by decide
  have p31 : Nat.Prime 31 := by decide
  have hpfL : (80061344).primeFactors = {2, 11, 23, 29, 31} := by
    rw [hL]
    rw [Nat.primeFactors_mul (a := 2 ^ 5 * 11 ^ 2 * 23 * 29) (b := 31) (by decide) (by decide)]
    rw [Nat.primeFactors_mul (a := 2 ^ 5 * 11 ^ 2 * 23) (b := 29) (by decide) (by decide)]
    rw [Nat.primeFactors_mul (a := 2 ^ 5 * 11 ^ 2) (b := 23) (by decide) (by decide)]
    rw [Nat.primeFactors_mul (a := 2 ^ 5) (b := 11 ^ 2) (by decide) (by decide)]
    rw [Nat.primeFactors_prime_pow (p := 2) (k := 5) (by decide) p2]
    rw [Nat.primeFactors_prime_pow (p := 11) (k := 2) (by decide) p11]
    rw [p23.primeFactors, p29.primeFactors, p31.primeFactors]
    decide
  have hpfR : (80061345).primeFactors = {3, 5, 7, 13, 19} := by
    rw [hR]
    rw [Nat.primeFactors_mul (a := 3 ^ 3 * 5 * 7 ^ 4 * 13) (b := 19) (by decide) (by decide)]
    rw [Nat.primeFactors_mul (a := 3 ^ 3 * 5 * 7 ^ 4) (b := 13) (by decide) (by decide)]
    rw [Nat.primeFactors_mul (a := 3 ^ 3 * 5) (b := 7 ^ 4) (by decide) (by decide)]
    rw [Nat.primeFactors_mul (a := 3 ^ 3) (b := 5) (by decide) (by decide)]
    rw [Nat.primeFactors_prime_pow (p := 3) (k := 3) (by decide) p3]
    rw [Nat.primeFactors_prime_pow (p := 7) (k := 4) (by decide) p7]
    rw [p5.primeFactors, p13.primeFactors, p19.primeFactors]
    decide
  have hone : 80061344 + 1 = 80061345 := by decide
  rw [hone, Nat.primeFactors_mul (a := 80061344) (b := 80061345) (by decide) (by decide), hpfL, hpfR]
  have hset : ({2, 11, 23, 29, 31} ∪ {3, 5, 7, 13, 19} : Finset ℕ) =
      {2, 3, 5, 7, 11, 13, 19, 23, 29, 31} := by decide
  rw [hset]
  have hsup : ({2, 3, 5, 7, 11, 13, 19, 23, 29, 31} : Finset ℕ).sup id = 31 := by decide
  have hcard : ({2, 3, 5, 7, 11, 13, 19, 23, 29, 31} : Finset ℕ).card = 10 := by decide
  rw [hsup, hcard]
  decide
