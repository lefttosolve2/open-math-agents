import Mathlib.Init

/-!
# Bounds on the number of constant rows from Boolean column statistics

Source: Berk U., https://mathoverflow.net/questions/264734
Credit: @Sprengmeister-dev

A matrix is an ordered list of rows. Its row count and the common row width
are required explicitly. A row is constant when every bit equals its first
bit. The summary contains the column sums followed by the complete matrix
of pairwise Hamming distances in row-major order.

The question asks for bounds determined by these summaries and forming a
proper subinterval of [0,n]. We ask for the sharp endpoints of such an
interval. A single procedure must work uniformly across matrices, and both
endpoints must occur for matrices with the given data.
-/

namespace OMA.S_mo_264734

abbrev Matrix := List (List Bool)

def columnSum (X : Matrix) (j : Nat) : Nat :=
  (X.map (fun r => (r[j]?.getD false).toNat)).sum

def columnDistance (X : Matrix) (j k : Nat) : Nat :=
  (X.map (fun r => (r[j]?.getD false != r[k]?.getD false).toNat)).sum

def summary (d : Nat) (X : Matrix) : List Nat :=
  (List.range d).map (columnSum X) ++
    (List.range d).flatMap (fun j => (List.range d).map (columnDistance X j))

def constantRows (X : Matrix) : Nat :=
  (X.map (fun r => (r.all (fun b => b == r.head?.getD false)).toNat)).sum

def attainable (n d : Nat) (data : List Nat) (k : Nat) : Prop :=
  ∃ X : Matrix, X.length = n ∧ (∀ r ∈ X, r.length = d) ∧
    summary d X = data ∧ constantRows X = k

theorem main :
    ∃ counts : Nat → Nat → List Nat → List Nat,
      ∀ n d : Nat, 0 < n → 0 < d → ∀ data : List Nat,
        (∀ k : Nat, k ∈ counts n d data ↔ attainable n d data k) ∧
        ((∃ k, attainable n d data k) →
          ∃ lo hi : Nat,
            (counts n d data).min? = some lo ∧ (counts n d data).max? = some hi ∧
            attainable n d data lo ∧ attainable n d data hi ∧
            (∀ k, attainable n d data k → lo ≤ k ∧ k ≤ hi) ∧
            hi ≤ n ∧ (0 < lo ∨ hi < n)) := by
  sorry

end OMA.S_mo_264734
