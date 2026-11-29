import Mathlib

/-!
# A379630: smallest parts of the partitions of n into consecutive parts, followed by the
corresponding odd divisors

Source: https://oeis.org/A379630 (related entries: https://oeis.org/A341971,
https://oeis.org/A341970, https://oeis.org/A237048, https://oeis.org/A235791,
https://oeis.org/A001227)

Name of the entry: "Irregular triangle read by rows in which row n lists the smallest parts of the
partitions of n into consecutive parts followed by the conjugate corresponding odd divisors of n
in accordance with the theorem of correspondence described in the Comments lines."

Conjecture (comment in the entry, Omar E. Pol, Dec 2024):
"Conjecture: the first A001227(n) terms in the n-th row are also the absolute values of the n-th
row of A341971."

Conventions and interpretation choices.
* Rows are indexed by n >= 1, as in the entry (offset 1).
* A partition of n into k consecutive parts is s, s+1, ..., s+k-1 with s >= 1 and sum n; it is
  determined by k. `smallestPart n k` searches s in 1..n; `parts n` lists the pairs (k, s) for
  k = 1..n in increasing k. This is the order of the EXAMPLE section ([21], [11, 10], [8, 7, 6],
  [6, 5, 4, 3, 2, 1] for n = 21).
* The corresponding odd divisor (comment of the entry): k if k is odd, otherwise the sum of the
  smallest and the largest part. `row n` is the list of smallest parts followed by the list of
  corresponding odd divisors in reverse order; this reading of "conjugate" is the one that
  reproduces the DATA (row 9 is 9, 4, 2, 3, 9, 1 and row 15 is 15, 7, 4, 1, 5, 3, 15, 1).
* A341971 (name: "row n lists the values in row n of A235791 whose indices are in row n of
  A341970; a number is signed when its index is even"; formula T(n,d) = (-1)^(k+1)*A235791(n,k);
  Mathematica program of that entry): `A341971row n` maps k to (-1)^(k+1) * A235791(n,k) over row
  n of A341970. A235791(n,k) = ceiling((n+1)/k - (k+1)/2), computed in ℚ. Row n of A341970 lists
  the indices k, 1 <= k <= A003056(n), with A237048(n,k) = 1, and A237048 and A003056 are defined
  as in the merged `statements/oeis-a237048.lean` (Hoft's formula: T(n,k) = 1 iff k(k+1)/2 <= n
  and k divides n - k(k+1)/2; natural subtraction is harmless because of the first condition).
* "The first A001227(n) terms of row n" is `(row n).take (A001227 n)`, with A001227(n) the number
  of odd divisors of n, and "absolute values" is `Int.natAbs` applied termwise. The equality of
  the two lists is stated for every n >= 1.

Data checks (by `#eval`): rows 1..24 of `row` concatenated equal all 98 DATA terms of A379630;
rows 1..31 of `A341971row` concatenated equal all 68 DATA terms of A341971; the rows of
`A341970row` concatenated start with all 92 DATA terms of A341970. The stated equality was also
evaluated to `true` for n = 1..39.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a379630

/-- The smallest part `s ≥ 1` of the partition of `n` into exactly `k` consecutive parts
`s, s+1, ..., s+k-1`, if there is one (it is then unique). -/
def smallestPart (n k : ℕ) : Option ℕ :=
  (List.range' 1 n).find? (fun s => ∑ i ∈ Finset.range k, (s + i) = n)

/-- The partitions of `n` into consecutive parts, as pairs (number of parts `k`, smallest part),
ordered by increasing number of parts. -/
def parts (n : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 n).filterMap (fun k => (smallestPart n k).map (fun s => (k, s)))

/-- The odd divisor corresponding to the partition with `k = p.1` parts and smallest part `p.2`:
`k` itself if `k` is odd, otherwise the sum of the smallest and the largest part. -/
def oddDivisor (p : ℕ × ℕ) : ℕ := if p.1 % 2 = 1 then p.1 else p.2 + (p.2 + p.1 - 1)

/-- Row `n` of A379630: the smallest parts, followed by the corresponding odd divisors in
reverse ("conjugate") order. -/
def row (n : ℕ) : List ℕ := (parts n).map Prod.snd ++ ((parts n).map oddDivisor).reverse

/-- A001227(n): the number of odd divisors of `n`. -/
def A001227 (n : ℕ) : ℕ := (n.divisors.filter (fun d => Odd d)).card

/-- A003056(n): the largest `k` with `k(k+1)/2 ≤ n`, the length of row `n` of A237048, A235791. -/
def A003056 (n : ℕ) : ℕ := Nat.findGreatest (fun k => k * (k + 1) / 2 ≤ n) n

/-- A237048: `T(n, k) = 1` if `k(k+1)/2 ≤ n` and `k ∣ n - k(k+1)/2`, otherwise `0`. -/
def A237048 (n k : ℕ) : ℕ := if k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2 then 1 else 0

/-- A235791: `T(n, k) = ceiling((n+1)/k - (k+1)/2)`. -/
def A235791 (n k : ℕ) : ℤ := ⌈((n : ℚ) + 1) / k - ((k : ℚ) + 1) / 2⌉

/-- Row `n` of A341970: the indices `k`, `1 ≤ k ≤ A003056(n)`, with `A237048(n, k) = 1`. -/
def A341970row (n : ℕ) : List ℕ := (List.range' 1 (A003056 n)).filter (fun k => A237048 n k = 1)

/-- Row `n` of A341971: the values `A235791(n, k)` for `k` in row `n` of A341970, with a minus
sign when `k` is even. -/
def A341971row (n : ℕ) : List ℤ := (A341970row n).map (fun k => (-1) ^ (k + 1) * A235791 n k)

/-- Pol's conjecture: the first A001227(n) terms of row n of A379630 are the absolute values of
row n of A341971. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (row n).take (A001227 n) = (A341971row n).map Int.natAbs := by
  sorry

end OMA.S_oeis_a379630
