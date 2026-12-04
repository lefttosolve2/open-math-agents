import Mathlib

/-!
# A101513: Triangle of least unused positive integers sharing a prime divisor with an entry in the preceding row

Source: https://oeis.org/A101513
Credit: @bufoproover

Rows are numbered from 1 and read in increasing order within each row. Row 1 is
[1] and row 2 is [2, 3], so a(1) = 1, a(2) = 2, and a(3) = 3. For n ≥ 3,
row n consists of the n least positive integers not used in earlier rows that
share a prime divisor with at least one entry in row n − 1. The empty list at
index 0 is a placeholder, not a row of the triangle.

A row is filled by scanning unused positive integers in increasing order and
stopping at its last entry. For an integer m ≥ 4, the first scan that reaches m
is therefore the first row from row 3 onward whose last entry is at least m.
The integer is postponed if it is relatively prime to every entry of the row
preceding that first scan, so that it cannot be placed when first scanned.

N. J. A. Sloane's conjectures of April 22, 2005 are:

1. An integer n ≥ 4 is postponed if and only if it is prime.
2. Every positive integer appears.
3. The primes appear in increasing order when the triangle is read by rows.
4. For every prime p, 2p appears in one row and p appears in the immediately
   following row. This retains the stated range, including p = 2 and p = 3.
5. Let c(i) = A018252(i) be the i-th positive nonprime in increasing order,
   indexed from 1 with c(1) = 1. Let π(x) count primes at most x. Define k
   from index 3 onward by k(3) = 4 and, for n ≥ 4, by the equation
   n(n + 1)/2 = π(floor(c(k(n − 1))/2)) + k(n).
   Then the last entry of row n is c(k(n)) for every n ≥ 3. The defining
   equations for k are imposed only on the stated indices.
-/

namespace OMA.S_oeis_a101513

noncomputable def rowsRev : ℕ → List (List ℕ)
  | 0 => []
  | n + 1 =>
    let prior := rowsRev n
    let next :=
      match n with
      | 0 => [1]
      | 1 => [2, 3]
      | _ =>
        List.ofFn (fun i : Fin (n + 1) =>
          Nat.nth
            (fun x : ℕ =>
              0 < x ∧ x ∉ prior.flatten ∧
                ∃ y ∈ prior.headD [], ¬ Nat.Coprime x y)
            i.val)
    next :: prior

noncomputable def row (n : ℕ) : List ℕ :=
  (rowsRev n).headD []

def postponed (m : ℕ) : Prop :=
  ∃ r : ℕ, 3 ≤ r ∧
    m ≤ (row r).getLastD 0 ∧
    (∀ s : ℕ, 3 ≤ s → s < r → (row s).getLastD 0 < m) ∧
    (∀ y ∈ row (r - 1), Nat.Coprime m y)

noncomputable def nonprime (i : ℕ+) : ℕ :=
  Nat.nth (fun x : ℕ => 0 < x ∧ ¬ Nat.Prime x) i.natPred

theorem main :
    (∀ n : ℕ, 4 ≤ n → (postponed n ↔ Nat.Prime n)) ∧
    (∀ n : ℕ, 0 < n → ∃ r : ℕ, 0 < r ∧ n ∈ row r) ∧
    (∀ p q r s : ℕ, Nat.Prime p → Nat.Prime q → p < q →
      p ∈ row r → q ∈ row s → r ≤ s) ∧
    (∀ p : ℕ, Nat.Prime p →
      ∃ r : ℕ, 0 < r ∧ 2 * p ∈ row r ∧ p ∈ row (r + 1)) ∧
    (∃ k : ℕ → ℕ+, (k 3).val = 4 ∧
      (∀ n : ℕ, 4 ≤ n →
        n * (n + 1) / 2 = Nat.primeCounting (nonprime (k (n - 1)) / 2) + (k n).val) ∧
      (∀ n : ℕ, 3 ≤ n → (row n).getLast? = some (nonprime (k n)))) := by
  sorry

end OMA.S_oeis_a101513
