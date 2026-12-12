import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Longest shortest open traveling-salesman path in the closed unit disk

Source: https://mathoverflow.net/questions/484277
Credit: Andres Fielbaum (question), @siddsg7 (answer).

We identify the plane with the complex numbers. There is no closing
edge, and both endpoints are free. Labelled configurations temporarily
allow collisions. In fact every maximizing configuration has distinct
entries. The target gives the optimal value to arbitrary precision
from finite maxima of minima of sums of square roots, with an explicit
one-sided error at each resolution k. Off-disk grid codes map to zero.

For exact selection one can also use real quantifier elimination.
The threshold test for a real t asks for n disk points with all n!
path sums at least t. Use nonnegative distance variables whose squares
are the squared coordinate differences summed over both axes. The
proved attainment and distinctness mean the right endpoint is included
and any witnesses there are a valid selection.
-/

namespace OMA.S_mo_484277
open Finset
noncomputable section
variable {n : ℕ}

def travel : List ℂ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => dist a b + travel (b :: xs)

def orders (n : ℕ) := (List.finRange n).permutations.toFinset

abbrev Config (n : ℕ) := Fin n → ℂ

def cost (p : Config n) : ℝ :=
  (orders n).inf' ⟨List.finRange n, List.mem_toFinset.mpr (List.mem_permutations.mpr (.refl _))⟩ fun l => travel (l.map p)

def valid (p : Config n) := ∀ i, ‖p i‖ ≤ 1

def best (p : Config n) := valid p ∧ ∀ q : Config n, valid q → cost q ≤ cost p

abbrev Digit (k : ℕ) := Bool × Fin (k+1)

def coord (k : ℕ) (a : Digit k) : ℝ :=
  if a.1 then -(a.2.val : ℝ) / k else (a.2.val : ℝ) / k

def point (k : ℕ) (a : Digit k × Digit k) : ℂ :=
  let z : ℂ := ⟨coord k a.1, coord k a.2⟩
  if ‖z‖ ≤ 1 then z else 0

def grid (n k : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun f : Fin n → Digit k × Digit k => cost (point k ∘ f)

def Claim : Prop := ∀ n : ℕ, 2 ≤ n →
  (∃ p : Config n, best p) ∧
  (∀ p : Config n, best p → Function.Injective p ∧
    ∀ k : ℕ, 0 < k → grid n k ≤ cost p ∧ cost p ≤ grid n k + 4 * n / k)

end

theorem main : Claim := by
  sorry
end OMA.S_mo_484277
