import Mathlib

/-!
# A354753: greedy sequence with pairwise products of neighbouring terms all distinct

Source: https://oeis.org/A354753

The entry is a greedy (Recamán-like) sequence: `a(1) = 1`, `a(2) = 2`, and for `n > 2`, `a(n)` is
the smallest positive number `k` that shares a factor with `a(n-1)` and whose product with `a(n-1)`
has not appeared as `a(i) * a(i-1)` for any `2 <= i < n`.

Encoding: the search only needs the last term and the set of products seen so far, so the state of
the construction is the pair `(last term, set of products)`. `state 0 = (2, {2})` is the state
after the first two terms (`1 * 2 = 2` is the only product so far), `next` finds the least
admissible `k` and `state (m+1)` extends the product set. `a n` reads off the `n`-th term:
`a 1 = 1` and `a n = (state (n - 2)).1` for `n >= 2`.

`next` uses `Nat.find` for "the smallest admissible `k`" and returns `0` only if no admissible `k`
exists. That cannot happen: the last term is at least `2`, so it has a prime divisor `p`, the
products `p * j * last` are pairwise distinct for `j >= 1`, and a set of `|seen|` products cannot
contain all of the `|seen| + 1` of them; so the `0` branch is never taken. (A proof would need the
invariant `2 <= last` along the construction; only that the branch is unreachable is needed for
faithfulness of the definition to the entry's rule.)

`main` is the entry's conjecture (the only open question about the sequence): every positive
integer occurs as a term. Note that `a(3) = 2 = a(2)`, and the conjecture is consistent with that
(the sequence provably repeats values), so the claim is surjectivity: every positive integer
appears, as the comment's data ("the smallest number not to have appeared is 1153" after 500000
terms) also indicates.

The values of `a` computed from this definition agree with the entry's b-file for `n = 1, ...,
10000`.

-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-stmt-1)
-/

namespace OMA.S_oeis_a354753

/-- The least `k >= 2` that shares a factor with `last` and whose product with `last` is not in
`seen`; `0` if there is no such `k` (unreachable, see the module notes). -/
noncomputable def next (seen : Finset ℕ) (last : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 2 ≤ k ∧ 1 < Nat.gcd k last ∧ k * last ∉ seen then Nat.find h else 0

/-- The state of the construction after `m` further terms: the current last term together with the
set of products `a(i) * a(i-1)` seen so far. -/
noncomputable def state : ℕ → ℕ × Finset ℕ
  | 0 => (2, {2})
  | m + 1 =>
      let s := state m
      let k := next s.2 s.1
      (k, insert (k * s.1) s.2)

/-- A354753(n): the `n`-th term of the greedy sequence. -/
noncomputable def a (n : ℕ) : ℕ := if n = 1 then 1 else (state (n - 2)).1

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a354753
