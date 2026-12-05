import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset

/-!
Source: https://mathoverflow.net/questions/212568

Each labelled binary matrix is represented by the support of each row.
This recurrence counts exactly the matrices with disjoint row and column
sums, separately for either parity. Its state retains the column totals
and the set of row sums seen so far; prefixes with the same state share
a completion count.
-/
namespace OMA.S_mo_212568

abbrev Row (n : ℕ) := Finset (Fin n)

def bit {n : ℕ} (r : Row n) (j : Fin n) : ℕ := if j ∈ r then 1 else 0

def good {n : ℕ} (A : Fin n → Row n) (p : ℕ) : Prop :=
  (∀ i j, (A i).card ≠ ∑ k, bit (A k) j) ∧ (∑ i, (A i).card) % 2 = p

def count (n p : ℕ) : ℕ → (Fin n → ℕ) → Finset ℕ → ℕ
  | 0, c, seen =>
    if (∀ j, c j ∉ seen) ∧ (∑ j, c j) % 2 = p then 1 else 0
  | t+1, c, seen =>
    ∑ r : Row n, count n p t (fun j => c j + bit r j) (insert r.card seen)

noncomputable def tally (n p : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun A : Fin n → Row n => good A p)).card

theorem main : ∀ n p, tally n p = count n p n (fun _ => 0) ∅ := by
  sorry

end OMA.S_mo_212568
