import Mathlib

/-!
# A373789: Indices of record high points in A372072.

Source: https://oeis.org/A373789
Credit: @ssepic

The conjecture (comment section): "Conjecture: Consists of 1, 4, 6, 10, and the primes."

Definitions from the entries:
* A373390 (offset 1): `a(n) = n` for `n <= 3`; for `n > 3`, `a(n)` is the smallest unused positive
  number that is coprime to `a(n-1)` but has a common factor with at least one of
  `a(1), ..., a(n-2)`. "Unused" means not among `a(1), ..., a(n-1)`; "has a common factor" means
  a common factor `> 1`, i.e. `gcd > 1`. Below, `terms n` is the list `[a(1), ..., a(n)]` and the
  next term is the least element of the set of admissible numbers. That set is never empty
  (the entry notes that `a(n-2)` times a large prime is always a candidate), so the infimum is
  a genuine minimum.
* A372072 (offset 1): where `n` appears in A373390, or `-1` if `n` never appears there.
* A373789: the indices `n ≥ 1` of the record high points of A372072, i.e. the `n` with
  `A372072(m) < A372072(n)` for all `1 ≤ m < n` (the first index `n = 1` is a record).

The conjecture says this set of indices is exactly `{1, 4, 6, 10} ∪ {primes}`.
-/

namespace OMA.S_oeis_a373789

open Classical

/-- Given `l = [a(1), ..., a(n-1)]` with `n > 3`, the term `a(n)`: the smallest positive number
not in `l`, coprime to the last entry `a(n-1)`, with a common factor `> 1` with some entry among
`a(1), ..., a(n-2)`. -/
noncomputable def nextTerm (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.Coprime k (l.getLastD 0) ∧
    ∃ j ∈ l.dropLast, 1 < Nat.gcd k j}

/-- `terms n = [a(1), ..., a(n)]` for A373390. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => if n < 3 then terms n ++ [n + 1] else terms n ++ [nextTerm (terms n)]

/-- A373390: `a(n)` for `n ≥ 1` (the value at `0` is not used). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLastD 0

/-- A372072: the index `i ≥ 1` with `a(i) = m` (the first one), or `-1` if there is none. -/
noncomputable def position (m : ℕ) : ℤ :=
  if h : ∃ i, 1 ≤ i ∧ a i = m then (Nat.find h : ℤ) else -1

/-- `n` is the index of a record high point of A372072. -/
def IsRecord (n : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < n → position m < position n

/-- The indices of record high points of A372072 are exactly `1, 4, 6, 10` and the primes. -/
theorem main : {n : ℕ | 1 ≤ n ∧ IsRecord n} = ({1, 4, 6, 10} : Set ℕ) ∪ {p | p.Prime} := by
  sorry

end OMA.S_oeis_a373789
