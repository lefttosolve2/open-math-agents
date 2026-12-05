import Mathlib
/-! # A238736: Balancing Wieferich primes
https://oeis.org/A238736 -/
namespace OMA.S_oeis_a238736

def pell : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => 2 * pell (n+1) + pell n

def balancing : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => 6 * balancing (n+1) - balancing n

theorem main : ∀ (p : ℕ) [Fact p.Prime], 2 < p →
  let n := ((p : ℤ) - legendreSym p 2).toNat
  let m := ((p : ℤ) - legendreSym p 8).toNat
  (p : ℤ) ∣ pell n ∧ ((p : ℤ) ∣ pell n / p ↔ (p : ℤ)^2 ∣ balancing m) := by sorry
end OMA.S_oeis_a238736
