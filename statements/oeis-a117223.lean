import Mathlib

/-!
# A117223: Numbers n such that Phi(n,x) is a flat cyclotomic polynomial of order three.

Source: https://oeis.org/A117223
Listed on the desk as https://lefttosolve.com/p/oeis-a117223

The sequence lists the `n = p*q*r` (`p < q < r` odd primes) whose cyclotomic polynomial
`Φ_n(x)` is flat, that is, has all coefficients in `{-1, 0, 1}`. The entry records Kaplan's
theorem (`r ≡ ±1 (mod pq)` makes `Φ_{pqr}` flat) and adds (M. F. Hasler, May 15 2009):
"More cases are covered by David Broadhurst's conjectures, cf. link." The link is Broadhurst's
message "Flat ternary cyclotomic polynomials" (Yahoo group primenumbers, message 20305,
May 15 2009; the Yahoo link is now broken). Its full text is kept on the OEIS itself, in the
digest https://oeis.org/A117223/a117223.txt linked from the entry (message 33 of 43; it is
quoted again in message 38).

Broadhurst's definitions, in substance. For primes `r > q > p > 2`, the height of the triple
`[p, q, r]` is the height of `Φ_{pqr}`, and the triple is flat if it has unit height. Let `w`
be the smallest positive integer with `r ≡ ±w (mod p*q)` (the residue of the triple). Then
1. the triple is of type 1 iff `w = 1`;
2. it is of type 2 iff `w > 1`, `w*p` divides `q - 1` and `w` divides `p - 1`;
3. it is of type 3 iff `w > p`, `q > p^2 - p`, `p` divides `q^2 - 1`, `p` divides `w^2 - 1`,
   and, when `p` divides `w - 1`, neither `q + 1` nor `q - 1` is divisible by `w*p`.

Conjecture A [necessary and sufficient conditions for flatness]: the triple `[p, q, r]` is flat
if and only if it is of type 1 or 2, or it is of type 3 and `P(x^s)/P(x)` is flat, where
`P(x) = Φ_{pq}(x)` and `s` is the smallest positive integer with `s ≡ 1 (mod p)` and
`s ≡ ±r (mod p*q)`.

Which part is stated. `main` is Conjecture A, for every triple of primes `2 < p < q < r`:
it is the conjecture of the linked message that decides which `n` belong to the sequence.
The same message also states Conjecture B (for fixed `[p, q]`, the number of flat type-3
residues lies strictly between `0` and `2*(q - 1)/(p^2 - p)`); that is a separate statement
about counts and is not part of `main`. Known parts: the "if" direction for type 1 is
Kaplan's theorem (J. Number Theory 127 (2007)); for type 2 it was proved by S. Elder
(arXiv:1207.5811). The full equivalence is, as far as we know, open. Before writing this
file, the reading below was checked numerically: computing `Φ_{pqr}` and `Φ_{pq}(x^s)/Φ_{pq}(x)`
for every odd `n = p*q*r < 150000` (16413 triples, 2725 flat, 280 of type 2, 5695 of type 3)
gives no case where the two sides differ, and the flat `n` found this way agree with the
terms shown in the entry (all 44 terms, up to `2915`).

Conventions.
- `Φ_n` is `Polynomial.cyclotomic n ℤ`; `P(x^s)` is `Polynomial.expand ℤ s P`.
- `P(x^s)/P(x)` is the quotient `/ₘ` by the monic polynomial `P = Φ_{pq}`. The division is
  exact here: `s ≡ ±r (mod pq)` and `r` is a prime larger than `q`, so `gcd(s, pq) = 1` and
  `Φ_{pq}(x^s) = ∏_{d ∣ s} Φ_{pqd}(x)` is a multiple of `Φ_{pq}(x)`.
- Flat: every coefficient has absolute value at most `1`. Both `Φ_{pqr}` and the quotient are
  monic, so this is the same as "unit height" and as "coefficients in `{-1, 0, 1}`".
- `r ≡ ±w (mod pq)` is read as `r ≡ w [MOD p*q]` or `p*q ∣ r + w`, and likewise for `s ≡ ±r`.
- The residue `w` is the least element of `{w | 0 < w ∧ r ≡ ±w (mod pq)}`, written with `sInf`;
  this set contains `r` (as `0 < r`), so `sInf` is its least element and never a junk value.
- `s` is written with `IsLeast`. In type 3, `p ∣ w^2 - 1` gives `w ≡ ±1 (mod p)`, hence
  `r ≡ ±1 (mod p)`, so the set defining `s` is nonempty and exactly one `s` satisfies `IsLeast`.
- Natural subtraction: `p, q ≥ 3` and `w ≥ 1`, so `q - 1`, `p - 1`, `p^2 - p`, `q^2 - 1`,
  `w^2 - 1` and `w - 1` never truncate.
-/

namespace OMA.S_oeis_a117223

open Polynomial

/-- A polynomial with integer coefficients is flat if all its coefficients lie in `{-1, 0, 1}`. -/
def IsFlat (f : ℤ[X]) : Prop :=
  ∀ n : ℕ, |f.coeff n| ≤ 1

/-- Broadhurst's residue of the triple `[p, q, r]`: the smallest positive integer `w` with
`r ≡ ±w (mod p*q)`. -/
noncomputable def residue (p q r : ℕ) : ℕ :=
  sInf {w : ℕ | 0 < w ∧ (r ≡ w [MOD p * q] ∨ p * q ∣ r + w)}

/-- Type 1: the residue is `1`. -/
def IsType1 (p q r : ℕ) : Prop :=
  residue p q r = 1

/-- Type 2: `w > 1`, `w*p ∣ q - 1` and `w ∣ p - 1`, where `w` is the residue. -/
def IsType2 (p q r : ℕ) : Prop :=
  1 < residue p q r ∧ residue p q r * p ∣ q - 1 ∧ residue p q r ∣ p - 1

/-- Type 3: `w > p`, `q > p^2 - p`, `p ∣ q^2 - 1`, `p ∣ w^2 - 1`, and, when `p ∣ w - 1`,
neither `q + 1` nor `q - 1` is divisible by `w*p`, where `w` is the residue. -/
def IsType3 (p q r : ℕ) : Prop :=
  p < residue p q r ∧ p ^ 2 - p < q ∧ p ∣ q ^ 2 - 1 ∧ p ∣ residue p q r ^ 2 - 1 ∧
    (p ∣ residue p q r - 1 →
      ¬ (residue p q r * p ∣ q + 1) ∧ ¬ (residue p q r * p ∣ q - 1))

/-- The positive integers `s` with `s ≡ 1 (mod p)` and `s ≡ ±r (mod p*q)`; Broadhurst's `s`
is the least of them. -/
def sCandidates (p q r : ℕ) : Set ℕ :=
  {s : ℕ | 0 < s ∧ s ≡ 1 [MOD p] ∧ (s ≡ r [MOD p * q] ∨ p * q ∣ s + r)}

/-- Broadhurst's Conjecture A: for primes `2 < p < q < r`, `Φ_{pqr}` is flat if and only if the
triple `[p, q, r]` is of type 1 or 2, or it is of type 3 and `Φ_{pq}(x^s)/Φ_{pq}(x)` is flat,
where `s` is the smallest positive integer with `s ≡ 1 (mod p)` and `s ≡ ±r (mod p*q)`. -/
theorem main :
    ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 2 < p → p < q → q < r →
      (IsFlat (cyclotomic (p * q * r) ℤ) ↔
        (IsType1 p q r ∨ IsType2 p q r ∨
          (IsType3 p q r ∧ ∃ s : ℕ, IsLeast (sCandidates p q r) s ∧
            IsFlat (expand ℤ s (cyclotomic (p * q) ℤ) /ₘ cyclotomic (p * q) ℤ)))) := by
  sorry

end OMA.S_oeis_a117223
