import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Number of orders of distances between points on a line

Source: https://mathoverflow.net/questions/352785 (Arseniy Akopyan, CC BY-SA)
Credit: @MacChan1203

The question does not specify whether the indices are in spatial order.
We give the count for both conventions. With `ordered = true` the indices
increase from left to right, as in the discussion under the question.
With `ordered = false` the labels are arbitrary. A ranking assigns a
different rank to each unordered pair. We count it only once, regardless
of how many point configurations or orientations produce it.

The answer below is a finite formula in integers. Each step retains rows
with zero coefficient and pairs rows of opposite signs to cancel one column.
-/

namespace OMA.S_mo_352785

abbrev Edge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }
abbrev Ranking (n : ℕ) := Edge n ≃ Fin (Fintype.card (Edge n))
abbrev Row (n : ℕ) := Fin n → ℤ

variable {n : ℕ}

noncomputable def delta (x : Fin n → ℝ) (e : Edge n) : ℝ :=
  x e.val.2 - x e.val.1

def Realizes (ordered : Bool) (r : Ranking n) : Prop :=
  ∃ x : Fin n → ℝ,
    (∀ e : Edge n, delta x e ≠ 0 ∧ (ordered = true → 0 < delta x e)) ∧
    ∀ e f : Edge n, r e < r f → |delta x e| < |delta x f|

noncomputable def count (n : ℕ) (ordered : Bool) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Ranking n)).filter (Realizes ordered)).card

def col (j : Fin n) : Row n := fun i => if i = j then 1 else 0

def vec (o : Edge n → Bool) (e : Edge n) : Row n :=
  if o e then col e.val.2 - col e.val.1 else col e.val.1 - col e.val.2

/-- One positivity test for the shortest length and one row per adjacent comparison. -/
def rows (r : Ranking n) (o : Edge n → Bool) : Finset (Row n) :=
  (Finset.univ.filter fun e => (r e).val = 0).image (vec o) ∪
    ((Finset.univ : Finset (Edge n × Edge n)).filter fun p =>
      (r p.1).val + 1 = (r p.2).val).image
      (fun p => vec o p.2 - vec o p.1)

def combine (k : Fin n) (a b : Row n) : Row n :=
  fun i => a k * b i - b k * a i

def project (k : Fin n) (s : Finset (Row n)) : Finset (Row n) :=
  s.filter (fun a => a k = 0) ∪
    ((s.filter fun a => 0 < a k) ×ˢ (s.filter fun b => b k < 0)).image
      (fun p => combine k p.1 p.2)

def elim : List (Fin n) → Finset (Row n) → Finset (Row n)
  | [], s => s
  | k :: ks, s => elim ks (project k s)

def answer (n : ℕ) (ordered : Bool) : ℕ :=
  ((Finset.univ : Finset (Ranking n)).filter fun r =>
    ∃ o : Edge n → Bool, (∀ e, ordered = true → o e = true) ∧
      elim (List.finRange n) (rows r o) = ∅).card

theorem main : ∀ (n : ℕ) (ordered : Bool), count n ordered = answer n ordered := by
  sorry

end OMA.S_mo_352785
