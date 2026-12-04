import Mathlib

/-!
# A227369: Positions where A227183 obtains new distinct values for the first time.

Source: https://oeis.org/A227369
Credit: @bufoproover

The stated formula is A227369(n) = A227370(A227368(n)) for every
nonnegative integer n. See the comments and conjectures at A227370. ([oeis.org](https://oeis.org/A227369/internal))

To compute A227183(k), read the maximal runs of equal digits in the binary
expansion of k from the least significant end, with no leading zeros. The
first part of the encoded partition is the first run length. Each subsequent
part is the previous part plus the next run length minus one. A227183(k) is
the sum of these parts. For k = 0 the list of parts is empty and the sum
is zero. ([oeis.org](https://oeis.org/A227183/internal))

All sequences are indexed from zero. A227368(n) is the least index k with
A227183(k) = n. A227369(n) is the n-th index in the increasing list of indices
k at which A227183(k) differs from every earlier value. A227370(n) is the
value of A227183 at that index. ([oeis.org](https://oeis.org/A227368))
-/

namespace OMA.S_oeis_a227369

def decodeRuns : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, offset =>
      let p := offset + r
      p :: decodeRuns rs (p - 1)

def a227183 (k : ℕ) : ℕ :=
  let runs := List.splitBy (fun x y => x == y) (Nat.digits 2 k)
  (decodeRuns (runs.map List.length) 0).sum

noncomputable def a227368 (n : ℕ) : ℕ :=
  Nat.nth (fun k => a227183 k = n) 0

noncomputable def a227369 (n : ℕ) : ℕ :=
  Nat.nth (fun k => ∀ j < k, a227183 j ≠ a227183 k) n

noncomputable def a227370 (n : ℕ) : ℕ :=
  a227183 (a227369 n)

theorem main : ∀ n : ℕ, a227369 n = a227370 (a227368 n) := by
  sorry

end OMA.S_oeis_a227369
