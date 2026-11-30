import Mathlib

/-!
# A319903: Number of ordered pairs (i,j) with 0 < i < j < prime(n)/2 such that (i^8 mod prime(n)) > (j^8 mod prime(n)).

Source: https://oeis.org/A319903
Credit: @vitvomacko

A319903(n) is the number of ordered pairs `(i, j)` with `0 < i < j < prime(n)/2` such that
`(i^8 mod prime(n)) > (j^8 mod prime(n))`. Zhi-Wei Sun (Sep 2018, see arXiv:1809.07766) records two
conjectures in the entry; we state both, every case, as one conjunction.

Conjecture 1: for an odd prime `p`, let `N` be the number of ordered pairs `(i, j)` with
`0 < i < j < p/2` and `(i^8 mod p) > (j^8 mod p)`. If `p ≡ 1 (mod 8)`, then `2 | N` if and only if
2 is a quartic residue modulo `p`; `N` is even if `p ≡ 3 (mod 8)`; `N ≡ (p-5)/8 (mod 2)` if
`p ≡ 5 (mod 8)`; and `N ≡ (h(-p)+1)/2 (mod 2)` if `p ≡ 7 (mod 8)`, where `h(-p)` is the class
number of the imaginary quadratic field `Q(sqrt(-p))`.

Conjecture 2: for an odd prime `p`, let `N'` be the number of ordered pairs `(i, j)` with
`0 < i < j < p/2` and `R(i^8, p) > R(j^8, p)`, where `R(k, p)` is the unique integer `r` among
`0, ..., (p-1)/2` with `k ≡ r` or `k ≡ -r (mod p)`. If `p ≡ 9 (mod 16)`, then `2 | N'` if and only if
2 is a quartic residue modulo `p`; if `p` is not congruent to 9 modulo 16, then
`N' ≡ floor((p+1)/8) (mod 2)`.

Conventions:
* For odd `p`, `0 < i < j < p/2` means `1 ≤ i < j ≤ (p-1)/2`.
* `N = t p` (this is the sequence itself: A319903(n) = `t (prime n)`), `N' = r p`, and
  `R(k, p) = min (k % p) (p - k % p)`, which is the absolute least residue in `0, ..., (p-1)/2`.
* 2 is a quartic residue modulo `p` if `x^4 ≡ 2 (mod p)` for some integer `x`.
* `h(-p)` for a prime `p ≡ 7 (mod 8)`: the discriminant `-p` is fundamental, so the class number of
  `Q(sqrt(-p))` equals the number of reduced binary quadratic forms `a x^2 + b x y + c y^2` of
  discriminant `b^2 - 4ac = -p` (all primitive, since `p` is prime), i.e. integer triples with
  `|b| ≤ a ≤ c` and `b ≥ 0` whenever `|b| = a` or `a = c`. The same count is used in the merged
  statement of the sibling entry A319882 (`OMA.S_oeis_a319882.h`). It is odd for such `p`, so
  `(h(-p)+1)/2` is an integer.
* `floor((p+1)/8)` and `(p-5)/8` are natural-number divisions (`p ≥ 5` in the second case).

Sanity checks (exact integer arithmetic): `t (prime n)` reproduces the b-file of A319903 for
n = 2..1000; the form count gives h(-7) = 1, h(-23) = 3, h(-31) = 3, h(-47) = 5, h(-71) = 7,
h(-79) = 5; and both conjectures, as stated below, hold for every odd prime p < 6000.
(The example lines of the entry compute with `R(i^8, p)` while the name and data use `i^8 mod p`;
the data follow the name, which is what Conjecture 1 is about.)

Related merged statements: A319480, A319882, A319894 (the analogous conjectures of Sun for squares
and fourth powers); this entry is the eighth-power case, a different statement.
-/

namespace OMA.S_oeis_a319903

/-- `R(k, p)`: the absolute least residue of `k` modulo `p`, in `0, ..., (p-1)/2` for odd `p`. -/
def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

/-- `N = t(p)`: the number of pairs `1 ≤ i < j ≤ (p-1)/2` with `i^8 mod p > j^8 mod p`. -/
def t (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((p - 1) / 2)).filter
    (fun ij => ij.1 < ij.2 ∧ ij.2 ^ 8 % p < ij.1 ^ 8 % p)).card

/-- `N' = r(p)`: the number of pairs `1 ≤ i < j ≤ (p-1)/2` with `R(i^8, p) > R(j^8, p)`. -/
def r (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((p - 1) / 2)).filter
    (fun ij => ij.1 < ij.2 ∧ R (ij.2 ^ 8) p < R (ij.1 ^ 8) p)).card

/-- The number of reduced binary quadratic forms of discriminant `-p`; for a prime `p ≡ 7 (mod 8)`
this is the class number `h(-p)` of `Q(sqrt(-p))`. -/
noncomputable def h (p : ℕ) : ℕ :=
  Set.ncard {f : ℤ × ℤ × ℤ | f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(p : ℤ) ∧ |f.2.1| ≤ f.1 ∧
    f.1 ≤ f.2.2 ∧ (f.2.1 < 0 → |f.2.1| ≠ f.1 ∧ f.1 ≠ f.2.2)}

/-- Sun's Conjectures 1 and 2 recorded in A319903, for every odd prime `p`. -/
theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 →
    ((p % 8 = 1 → (t p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p])) ∧
      (p % 8 = 3 → t p % 2 = 0) ∧
      (p % 8 = 5 → t p % 2 = (p - 5) / 8 % 2) ∧
      (p % 8 = 7 → t p % 2 = (h p + 1) / 2 % 2)) ∧
    ((p % 16 = 9 → (r p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p])) ∧
      (p % 16 ≠ 9 → r p % 2 = (p + 1) / 8 % 2)) := by
  sorry

end OMA.S_oeis_a319903
