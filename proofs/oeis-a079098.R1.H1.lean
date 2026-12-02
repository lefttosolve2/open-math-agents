import OMAReductions.R_oeis_a079098_R1
import Mathlib

/-!
Step oeis-a079098.R1.H1: hypothesis H1 of reduction oeis-a079098.R1.

Andrica's inequality `sqrt p(i+1) - sqrt p(i) < 1` from the integer core
`(p(i+1) - p(i) - 1)^2 < 4 p(i)`.

Proof.  Write `a = p(i)`, `b = p(i+1)` and `g = b - a`; consecutive primes satisfy `a < b`, so
`g >= 1` and `a >= 2`.  The integer hypothesis, read over the reals, says `(g - 1)^2 < 4a`, and since
`g - 1 >= 0` this gives `g - 1 < 2 sqrt a`, i.e. `g < 1 + 2 sqrt a`.  Adding `a` on both sides,
`b < a + 1 + 2 sqrt a = (1 + sqrt a)^2`, so taking square roots gives `sqrt b < 1 + sqrt a`, which is
exactly the claimed inequality.  (No sorry, no extra axioms.)
-/

open OMA.R_oeis_a079098_R1 OMA.S_oeis_a079098

namespace OeisA079098Andrica

/-- The algebraic core: for natural numbers `a < b` with `(b - a - 1)^2 < 4a`, the gap of the square
roots is less than `1`. -/
theorem sqrt_gap_lt_one {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (h : (b - a - 1) ^ 2 < 4 * a) : Real.sqrt (b : ℝ) - Real.sqrt (a : ℝ) < 1 := by
  have hga : 1 ≤ b - a := by omega
  have hcast : (((b - a - 1 : ℕ)) : ℝ) ^ 2 < 4 * (a : ℝ) := by
    exact_mod_cast h
  have hnonneg : (0 : ℝ) ≤ ((b - a - 1 : ℕ) : ℝ) := by positivity
  have hsqrta : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) :=
    Real.sq_sqrt (by positivity)
  -- `g - 1 < 2 sqrt a`
  have hstep : ((b - a - 1 : ℕ) : ℝ) < 2 * Real.sqrt (a : ℝ) := by
    nlinarith [hsqrta, hcast, hnonneg, Real.sqrt_nonneg (a : ℝ)]
  -- rewrite the natural subtraction over the reals
  have hb_eq : (b : ℝ) = (a : ℝ) + ((b - a - 1 : ℕ) : ℝ) + 1 := by
    have hnat : b = a + (b - a - 1) + 1 := by omega
    exact_mod_cast hnat
  -- `b < (1 + sqrt a)^2`
  have hb : (b : ℝ) < (1 + Real.sqrt (a : ℝ)) ^ 2 := by
    nlinarith [hstep, hb_eq, hsqrta]
  -- take square roots
  have hs : Real.sqrt (b : ℝ) < 1 + Real.sqrt (a : ℝ) := by
    have h1 := Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ (b : ℝ)) hb
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt (a : ℝ))] at h1
  linarith

/-- Consecutive primes strictly increase. -/
theorem prime_lt_succ {i : ℕ} (hi : 1 ≤ i) : prime i < prime (i + 1) := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hmono := Nat.nth_strictMono (p := Nat.Prime) hinf
  have hidx : i - 1 < i + 1 - 1 := by omega
  have h := hmono hidx
  simpa [prime] using h

/-- `p(i) >= 2` for `i >= 1`. -/
theorem two_le_prime {i : ℕ} (hi : 1 ≤ i) : 2 ≤ prime i := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hmono : Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime (i - 1) :=
    Nat.nth_monotone (p := Nat.Prime) hinf (by omega)
  have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have h2 : (2 : ℕ) ≤ Nat.nth Nat.Prime (i - 1) := by omega
  simpa [prime] using h2

end OeisA079098Andrica

theorem OMA.solution : OMA.R_oeis_a079098_R1.H1 := by
  intro h i hi
  exact OeisA079098Andrica.sqrt_gap_lt_one (OeisA079098Andrica.two_le_prime hi)
    (OeisA079098Andrica.prime_lt_succ hi) (h i hi)
