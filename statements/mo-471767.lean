import Mathlib

/-!
# Fast and simple algorithm for the A329369

Source: https://mathoverflow.net/questions/471767
Credit: @bufoproover

Let `a(n)` be A329369. For a nonnegative integer `n`, write its binary
digits least significant first as `b(0), b(1), …`, with omitted leading
digits equal to zero. For `m` large enough that all nonzero bits have
index less than `m - 1`, count the permutations `σ` of `{1, …, m}` whose
excedance set `{p : σ(p) > p}` is exactly the set of positions `m - i`
with `1 ≤ i < m` and `b(i - 1) = 1`. Increasing `m` by one shifts the
prescribed positions up by one and forces the new first position to be
fixed, so the count is unchanged. The formalization takes
`m = Nat.size n + 1`, and the element `p` of `Fin m` represents position
`p.val + 1`. In particular, `a(0) = 1`. The source also gives the
recurrence
`a(2^r * (2*k + 1)) = ∑_{j=0}^r binom(r + 1, j) * a(2^j * k)`
for nonnegative integers `r` and `k`.

Let `ν₂` be the number of binary trailing zeros of a positive integer
(A007814), and let `wt(n)` be the number of ones in the binary expansion
of `n` (A000120), with `wt(0) = 0`.

To compute `b(n)`, set `L = wt(n) + 1` and start with `A = 2*n + 1`.
For `i = 1, …, L`, in order, set `B = ν₂(A)`, store `s_i = B + 1`,
and replace `A` by `⌊A / 2^(B + 1)⌋`. Each step removes one set bit,
so `A` is positive whenever `ν₂` is called. Reverse `s`, initialize
an integer vector `t` of length `L` with all entries equal to one,
and reset `A = L`. For `i = 1, …, A - 1` in increasing order, set
`B = A - i`. Then for `j = 1, …, B` in increasing order, set
`C = B - j + 2` and replace only `t_j` by
`t_j * C^(s_B) - t_(j+1) * (C - 1)^(s_B)`, using the current entries.
The output `b(n)` is the final `t_1`. The vectors in this description
are one-based; the Lean arrays are zero-based, and all accesses are
in bounds.

The conjecture is that `b(n) = a(n)` for every nonnegative integer `n`,
including zero, with the count viewed as an integer.
-/

namespace OMA.S_mo_471767

def a (n : ℕ) : ℕ :=
  let m := Nat.size n + 1
  let target := (Finset.univ : Finset (Fin m)).filter
    (fun p => p.val + 1 < m ∧ n.testBit (m - (p.val + 1) - 1) = true)
  ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
    (fun σ => (Finset.univ : Finset (Fin m)).filter (fun p => p < σ p) = target)).card

noncomputable def b (n : ℕ) : ℤ := Id.run do
  let len := (Nat.bitIndices n).length + 1
  let mut x := 2 * n + 1
  let mut s : Array ℕ := Array.emptyWithCapacity len
  for _ in List.range len do
    let d := padicValNat 2 x + 1
    s := s.push d
    x := x / 2 ^ d
  s := s.reverse
  let mut t := Array.replicate len (1 : ℤ)
  for i in List.range' 1 (len - 1) do
    let B := len - i
    let d := (s[B - 1]?).getD 0
    for j in List.range' 1 B do
      let c := Int.ofNat (B - j + 2)
      let u := (t[j - 1]?).getD 0
      let v := (t[j]?).getD 0
      t := t.setIfInBounds (j - 1) (u * c ^ d - v * (c - 1) ^ d)
  return (t[0]?).getD 0

theorem main : ∀ n : ℕ, b n = (a n : ℤ) := by
  sorry

end OMA.S_mo_471767
