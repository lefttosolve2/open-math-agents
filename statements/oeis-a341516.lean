import Mathlib

/-!
# A341516: the Collatz function T (A014682) conjugated by the unary-binary encoding

Source: https://oeis.org/A341516
Credit: @trnorga

OEIS defines (Antti Karttunen, Feb 2021)

  a(n) = A005940(1 + A014682(A156552(n))),

where A014682 is the Collatz function `T` (`m -> m/2` for even `m`, `m -> (3m + 1)/2` for odd
`m`), A156552 is the unary-encoded compressed prime factorization of `n`, and A005940 is its
inverse permutation of the positive integers (the Doudna sequence). Concretely, A156552 writes
each prime factor `p` of `n`, with multiplicity, as a block of `1`s at the bit indexed by
`pi'(p)` plus the number of prime factors used so far, and A005940 reads the binary expansion of
`m - 1` from the least significant bit, multiplying a running product by the current prime on a
`1` and advancing to the next prime on a `0`. This entry is the A014682 variant of A341515,
which conjugates the 3x+1 map A006370 instead.

The entry states its conjecture in the COMMENTS field: Collatz-conjecture can be formulated via
this sequence by postulating that all iterations of `a(n)`, starting from any `n > 1`, will
eventually reach the cycle [2, 3]. Here that cycle is the set `{2, 3}`, closed under `a`
(`a 2 = 3` and `a 3 = 2`); `a 1 = 1` is a separate fixed point, which is why the entry excludes
`n = 1`. This is the Collatz conjecture transported through the conjugacy `A156552`, nothing
more: it is not a classical theorem, and the entry gives no proof.
-/

namespace OMA.S_oeis_a341516

noncomputable section

/-- The `j`-th prime, counted from `0`: `kthPrime 0 = 2`, `kthPrime 1 = 3`, `kthPrime 2 = 5`. -/
def kthPrime (j : ℕ) : ℕ := Nat.nth Nat.Prime j

/-- Decoding half of A005940: read the digits of a number written in base two, least significant
digit first. A digit `1` multiplies the accumulator `acc` by the current prime (index `j`) and
keeps the index, a digit `0` advances to the next prime. -/
def doudnaDecode : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | b :: rest, j, acc =>
      if b = 0 then doudnaDecode rest (j + 1) acc else doudnaDecode rest j (acc * kthPrime j)

/-- A005940 (the Doudna sequence): read the binary expansion of `n - 1` with `doudnaDecode`
starting at the first prime. The exponent of the `(j+1)`-st prime in `a005940 n` is the length of
the `j`-th maximal run of `1`s in that expansion. -/
def a005940 (n : ℕ) : ℕ := doudnaDecode (Nat.digits 2 (n - 1)) 0 1

/-- A156552 (unary-encoded compressed prime factorization). For each prime factor `p` of `n`,
listed in increasing order and with multiplicity at position `i`, the bit at index `pi'(p) + i`
is set, `pi'` being the number of primes below `p`. Equivalently the `i`-th prime factor
contributes `2 ^ (pi'(p) + i)`. -/
def a156552 (n : ℕ) : ℕ :=
  (n.primeFactorsList.mapIdx fun i p => 2 ^ (Nat.primeCounting' p + i)).sum

/-- A014682: the Collatz function, `m -> m/2` on even `m` and `m -> (3m + 1)/2` on odd `m`. -/
def collatzT (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else (3 * m + 1) / 2

/-- A341516: the Collatz function conjugated by A156552, i.e. `A005940(1 + A014682(A156552(n)))`. -/
def a (n : ℕ) : ℕ := a005940 (1 + collatzT (a156552 n))

/-- A341516, as the entry states it (COMMENTS): every trajectory of `a` starting from `n > 1`
eventually reaches the cycle `2 -> 3 -> 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, (a^[k]) n ∈ ({2, 3} : Finset ℕ) := by
  sorry

end

end OMA.S_oeis_a341516
