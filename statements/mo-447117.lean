import Mathlib

/-!
Source: https://mathoverflow.net/questions/447117

The precise yes-or-no question is whether the relative position of
two unipotent-fixed Borel subgroups equals the Robinson–Schensted
permutation of their two tableaux for every pair.

For general linear groups a Borel subgroup is the stabilizer of a
complete flag. Over the algebraic closure of a finite field, a
unipotent operator is written as identity plus a nilpotent operator N.
Its fixed flags are the chains of subspaces preserved by N. The flag
tableau records the Jordan type on each subspace, specified by the
ranks of the powers of N. The relative position is specified by
intersection dimensions. Robinson–Schensted is row insertion, with
zero-based labels for both coordinates and tableau entries.

The MathOverflow answer explains that the equality is about generic
pairs of flags, and fails for arbitrary pairs such as a flag paired
with itself in a positive-dimensional component.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_447117

open Set

abbrev Tableau := List (List ℕ)

structure CompleteFlag (K : Type) [Field K] (n : ℕ) where
  sub : Fin (n + 1) → Submodule K (Fin n → K)
  mono : Monotone sub
  dim : ∀ i, Module.finrank K (sub i) = i.val

def Fixed {K : Type} [Field K] {n : ℕ}
    (N : Module.End K (Fin n → K)) (F : CompleteFlag K n) : Prop :=
  ∀ i, (F.sub i).map N ≤ F.sub i

def Standard (T : Tableau) (n : ℕ) : Prop :=
  T.flatten.Perm (List.range n) ∧
    (∀ r ∈ T, r ≠ [] ∧ r.Pairwise (· < ·)) ∧
    T.Pairwise fun r s => s.length ≤ r.length ∧
      (r.zip s).all (fun q => decide (q.1 < q.2)) = true

def RankFromTableau (T : Tableau) (i k : ℕ) : ℕ :=
  (T.map fun r => (r.filter fun a => decide (a < i)).length - k).sum

def Attached {K : Type} [Field K] {n : ℕ} (N : Module.End K (Fin n → K))
    (F : CompleteFlag K n) (T : Tableau) : Prop :=
  Standard T n ∧ ∀ (i : Fin (n + 1)) (k : ℕ),
    Module.finrank K ((F.sub i).map (N ^ k)) = RankFromTableau T i.val k

def Relative {K : Type} [Field K] {n : ℕ} (F G : CompleteFlag K n)
    (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin (n + 1), Module.finrank K (F.sub i ⊓ G.sub j : Submodule K (Fin n → K)) =
    (Finset.univ.filter fun k : Fin n => k.val < j.val ∧ (w k).val < i.val).card

def bump (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | y :: ys =>
    if x < y then (x :: ys, some y) else
      let (tail, kicked) := bump x ys
      (y :: tail, kicked)

def insertRow (label : ℕ) (x : ℕ) : Tableau → Tableau → Tableau × Tableau
  | [], _ => ([[x]], [[label]])
  | row :: rows, recRow :: recRows =>
    let (row', kicked) := bump x row
    match kicked with
    | none => (row' :: rows, (recRow ++ [label]) :: recRows)
    | some y =>
      let (rows', recRows') := insertRow label y rows recRows
      (row' :: rows', recRow :: recRows')
  | _, [] => ([[x]], [[label]])

def RS {n : ℕ} (w : Equiv.Perm (Fin n)) : Tableau × Tableau :=
  (List.finRange n).foldl (fun (state : Tableau × Tableau) k =>
    insertRow k.val (w k).val state.1 state.2) ([], [])

theorem main :
    ∀ (Fq : Type) [Field Fq] [Finite Fq] (n : ℕ)
      (N : Module.End (AlgebraicClosure Fq) (Fin n → AlgebraicClosure Fq)),
      IsNilpotent N →
      ∀ F G : CompleteFlag (AlgebraicClosure Fq) n, Fixed N F → Fixed N G →
        ∀ T S : Tableau, Attached N F T → Attached N G S →
          ∀ w : Equiv.Perm (Fin n), Relative F G w ↔ RS w = (T, S) := by
  sorry

end OMA.S_mo_447117
