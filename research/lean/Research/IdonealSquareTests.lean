import Mathlib

/-!
# Two necessary primality tests for a square neighbor of an idoneal number

If a prime p > 43 survives the factorization test for p²−1, the integers
(p²+3)/4 and (p²+8)/3 must both be prime. Taking the least prime factor
of either composite would produce a forbidden representation.
-/

namespace IdonealSquare

private theorem residueData (p : ℕ) (hp : p.Prime) (hbig : 43 < p) :
    p ^ 2 % 8 = 1 ∧ p ^ 2 % 3 = 1 ∧ p ^ 2 % 5 ≠ 2 := by
  have hodd : p % 2 = 1 := (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))
  have hthree : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have powmod (q : ℕ) : p ^ 2 % q = (p % q * (p % q)) % q := by rw [pow_two, ← Nat.mul_mod]
  constructor
  · rw [powmod]
    obtain h | h | h | h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    all_goals simp [h]
  constructor
  · rw [powmod]
    obtain h | h : p % 3 = 1 ∨ p % 3 = 2 := by omega
    all_goals simp [h]
  · rw [powmod]
    have h : p % 5 < 5 := Nat.mod_lt _ (by decide)
    interval_cases p % 5 <;> decide

private theorem prime_test {p t a d : ℕ} (hpos : 1 < t) (hsize : t < p ^ 2)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ t → 2 * a < q)
    (hcast : p ^ 2 - 1 + a ^ 2 = d * t) (ha : 0 < a)
    (hlocal : ∀ q a : ℕ, q.Prime → q < p → 0 < a → 2 * a < q → ¬ q ∣ p ^ 2 - 1 + a ^ 2) :
    t.Prime := by
  by_contra h
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ t := Nat.minFac_dvd t
  have hle : q ^ 2 ≤ t := Nat.minFac_sq_le_self (by omega) h
  have hqp : q < p := by nlinarith
  exact hlocal q a hq hqp ha (hlarge q hq hd) (hcast ▸ dvd_mul_of_dvd_right hd d)

theorem two_quadratic_primes {p : ℕ} (hp : p.Prime) (hbig : 43 < p)
    (h9 : p ^ 2 % 9 ≠ 1)
    (hlocal : ∀ q a : ℕ, q.Prime → q < p → 0 < a → 2 * a < q → ¬ q ∣ p ^ 2 - 1 + a ^ 2) :
    ((p ^ 2 + 3) / 4).Prime ∧ ((p ^ 2 + 8) / 3).Prime := by
  obtain ⟨h8, h3, h5⟩ := residueData p hp hbig
  have hs : 1849 < p ^ 2 := by nlinarith
  constructor
  · apply prime_test (p := p) (a := 2) (d := 4) (by omega) (by omega) _ (by norm_num; omega) (by decide) hlocal
    intro q hq hd
    by_contra! hsmall
    have := hq.two_le
    interval_cases q <;> norm_num at * <;> omega
  · apply prime_test (p := p) (a := 3) (d := 3) (by omega) (by omega) _ (by norm_num; omega) (by decide) hlocal
    intro q hq hd
    by_contra! hsmall
    have := hq.two_le
    interval_cases q <;> norm_num at * <;> omega

end IdonealSquare

#print axioms IdonealSquare.two_quadratic_primes
