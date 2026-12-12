import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Refining major-index residues by the added row

Source: https://mathoverflow.net/questions/458679
Credit: MathOverflow question, Darij Grinberg's comments for the known
unrestricted result via Pieri, @siddsg7 for this row-restricted solution.

Use zero-based rows. A partition is represented by its finitely supported
row lengths. We require weakly decreasing row lengths.
For a partition, removing a corner chooses the position of the largest
entry. The resulting tableau word lists row numbers in decreasing order
of entries. Thus a descent at position i contributes i when the row of
i+1 is larger than that of i. 'tableaux' sums a weight over these words.

For each original tableau try the n+1 insertion positions. Insert a
mark at row 0, then process subsequent original entries in increasing
order of label. If the current entry would occupy the marked row, move
both it and the mark down one row. Otherwise keep both rows as they are.
The final mark is the added row. The recursion 'older' sums the trials
except insertion at the very end. 'trials' includes that case.

For every residue exactly one trial per original tableau qualifies.
Count it if its mark is below the cutoff d in the numbering, meaning
one of the first d rows. In particular at d equal to the height, the
excluded cases are exactly those whose mark reaches the new last row.
This answers the restricted question without enumerating tableaux of
the enlarged shapes. The stronger weight identity keeps the entire
output word and marked row, before any specialization.
-/

namespace OMA.S_mo_458679
open Finset
abbrev Shape := ℕ →₀ ℕ
abbrev Word := List ℕ
abbrev Test := ℕ → Word → ℕ

def corners (μ : Shape) := μ.support.filter fun i => μ (i+1) < μ i
def places (μ : Shape) := insert 0 ((corners μ).image Nat.succ)
noncomputable def up (μ : Shape) (p : ℕ) := μ + Finsupp.single p 1
noncomputable def down (μ : Shape) (r : ℕ) := μ - Finsupp.single r 1

noncomputable def tableaux : ℕ → Shape → (Word → ℕ) → ℕ
  | 0, μ, f => if μ = 0 then f [] else 0
  | n+1, μ, f => ∑ r ∈ corners μ, tableaux n (down μ r) (fun w => f (r::w))

noncomputable def enlarged (n : ℕ) (μ : Shape) (F : Test) :=
  ∑ p ∈ places μ, tableaux (n+1) (up μ p) (F p)

def rise : Word → ℕ → Bool
  | [], _ => false
  | a::_, r => decide (a < r)

def major : Word → ℕ
  | [] => 0
  | r::w => major w + if rise w r then w.length else 0

def row (r p : ℕ) := if p = r then r+1 else r
def mark (r p : ℕ) := if p = r then r+1 else p
def pull (r : ℕ) (F : Test) : Test := fun p u => F (mark r p) (row r p :: u)

def older : Word → Test → ℕ
  | [], _ => 0
  | r::w, F => pull r F 0 (0::w) + older w (pull r F)

def trials (w : Word) (F : Test) := F 0 (0::w) + older w F

def residue (n r : ℕ) : Test := fun _ w => if major w % (n+1) = r then 1 else 0
def firstRows (n d r : ℕ) : Test := fun p w => if p < d then residue n r p w else 0

def diagram (μ : Shape) := ∀ i, μ (i+1) ≤ μ i

def Claim : Prop :=
  (∀ n μ F, diagram μ → enlarged n μ F = tableaux n μ (fun w => trials w F)) ∧
  (∀ (w : Word) (f : ℕ → ℕ), trials w (fun _ u => f (major u)) =
    ∑ j ∈ range (w.length+1), f (major w + j)) ∧
  (∀ (w : Word) (r : ℕ), r ≤ w.length → trials w (residue w.length r) = 1) ∧
  (∀ n μ r, diagram μ → r ≤ n → enlarged n μ (residue n r) = tableaux n μ (fun _ => 1)) ∧
  (∀ n μ d r, diagram μ → r ≤ n → enlarged n μ (firstRows n d r) =
    tableaux n μ (fun w => if trials w (firstRows n d r) = 1 then 1 else 0))

theorem main : Claim := by
  sorry

end OMA.S_mo_458679
