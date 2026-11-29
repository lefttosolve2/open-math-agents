import Mathlib

/-!
# Fast and simple algorithm for the A329369

Source: https://mathoverflow.net/questions/471767
Credit: @zarnab222-dev

The sequence a = A329369 satisfies a(0) = 1 and a(2^m (2k+1)) = sum over 0 <= j <= m of
binomial(m+1, j) a(2^j k); this recurrence determines a uniquely. The source defines b(n) by an
explicit algorithm and states: I conjecture that b(n) = a(n). This states the conjecture for
n < 256 only (a finite range): every a satisfying the recurrence agrees with b below 256.
The algorithm, as in the source and its PARI/GP code: from A = 2n+1, repeatedly take
B = nu_2(A), record s_i = B + 1 and replace A by floor(A / 2^(B+1)), until A = 0; reverse s
(length L); start with t = (1, ..., 1) of length L; for i = 1, ..., L-1 put B = L - i and for
j = 1, ..., B, with C = B - j + 2, replace t_j by t_j C^(s_B) - t_(j+1) (C-1)^(s_B) (the old
t_(j+1), not yet updated); finally b(n) = t_1. Here nu_2 is computed by repeated halving with
enough fuel, lists are 0-indexed (s_B is s.getD (B - 1) 0), and t has integer entries.
-/

namespace OMA.S_mo_471767

/-- nu_2(A) by repeated halving, with fuel f (fuel A is enough). -/
def v2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, A => if 0 < A ∧ A % 2 = 0 then v2 f (A / 2) + 1 else 0

/-- The recorded values B + 1, in order, starting from A (fuel f; fuel A is enough). -/
def sList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, A => if A = 0 then [] else (v2 A A + 1) :: sList f (A / 2 ^ (v2 A A + 1))

/-- One pass of the inner loop for a given B, with exponent e = s_B: entry j0 (that is,
j = j0 + 1) becomes t_j C^e - t_(j+1) (C-1)^e with C = B - j + 2 = B + 1 - j0. -/
def step (e B : ℕ) (t : List ℤ) : List ℤ :=
  (List.range B).map (fun j0 => t.getD j0 0 * ((B + 1 - j0 : ℕ) : ℤ) ^ e -
    t.getD (j0 + 1) 0 * ((B - j0 : ℕ) : ℤ) ^ e) ++ t.drop B

/-- The value b(n) of the algorithm. -/
def b (n : ℕ) : ℤ :=
  let s := (sList (2 * n + 1) (2 * n + 1)).reverse
  let L := s.length
  ((List.range (L - 1)).foldl (fun t i => step (s.getD (L - (i + 1) - 1) 0) (L - (i + 1)) t)
    (List.replicate L 1)).headD 0

theorem main : ∀ a : ℕ → ℤ, a 0 = 1 →
    (∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
      ∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℤ) * a (2 ^ j * k)) →
    ∀ n : ℕ, n < 256 → b n = a n := by
  sorry

end OMA.S_mo_471767
