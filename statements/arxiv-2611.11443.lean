import Mathlib

/-!
# Order axioms of the Hilbert plane: finite independence models

Source: https://arxiv.org/abs/2611.11443, Section 4 (Models 4.1 to 4.4), Roberto Volpe,
"Order Axioms of the Hilbert Plane: Redundancies and Finite Independence Models".

Greenberg's incidence axioms I1-I3 and order axioms O1-O4 are formalized for a structure with a
finite set of lines (each line a finite set of points) and a ternary betweenness relation.
Segments and sides follow Definition 2.1 of the paper (two points off `l` are on the same side if
equal or their segment misses `l`, on opposite sides if distinct and their segment meets `l`).
The theorem states that finite models exist (with 3, 3 and 9 points) where respectively
O2 fails (Model 4.1), O1 fails (Model 4.2), and O3 fails (Model 4.3), while all the other
incidence and order axioms hold.

Not covered: Model 4.4 (25 points, O4(i) fails), the redundancy theorems of Section 3 and the congruence remarks of Section 5.
-/

namespace OMA.S_arxiv_2611_11443

/-- Points `P`, lines (as finite sets of points) and a betweenness relation `Betw A B C`
(`A - B - C`). -/
structure IncOrder (P : Type) where
  lines : Finset (Finset P)
  Betw : P → P → P → Prop

namespace IncOrder
variable {P : Type} (M : IncOrder P)

/-- `X` lies on the segment `AB`: `X` is an endpoint or `A - X - B`. -/
def InSeg (A B X : P) : Prop := X = A ∨ X = B ∨ M.Betw A X B

def SameSide (l : Finset P) (A B : P) : Prop :=
  A = B ∨ ¬ ∃ X, M.InSeg A B X ∧ X ∈ l

def OppSide (l : Finset P) (A B : P) : Prop :=
  A ≠ B ∧ ∃ X, M.InSeg A B X ∧ X ∈ l

def I1 : Prop := ∀ A B : P, A ≠ B → ∃ l ∈ M.lines, A ∈ l ∧ B ∈ l ∧
  ∀ l' ∈ M.lines, A ∈ l' → B ∈ l' → l' = l

def I2 : Prop := ∀ l ∈ M.lines, ∃ A B : P, A ≠ B ∧ A ∈ l ∧ B ∈ l

def I3 : Prop := ∃ A B C : P, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
  ¬ ∃ l ∈ M.lines, A ∈ l ∧ B ∈ l ∧ C ∈ l

def O1 : Prop := ∀ A B C : P, M.Betw A B C →
  (A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ ∃ l ∈ M.lines, A ∈ l ∧ B ∈ l ∧ C ∈ l) ∧ M.Betw C B A

def O2 : Prop := ∀ B D : P, B ≠ D → ∃ l ∈ M.lines, B ∈ l ∧ D ∈ l ∧
  ∃ A C E : P, A ∈ l ∧ C ∈ l ∧ E ∈ l ∧ M.Betw A B D ∧ M.Betw B C D ∧ M.Betw B D E

/-- Exactly one of three distinct collinear points is between the other two. -/
def O3 : Prop := ∀ A B C : P, A ≠ B → B ≠ C → A ≠ C → (∃ l ∈ M.lines, A ∈ l ∧ B ∈ l ∧ C ∈ l) →
  (M.Betw A B C ∧ ¬ M.Betw B A C ∧ ¬ M.Betw A C B) ∨
  (¬ M.Betw A B C ∧ M.Betw B A C ∧ ¬ M.Betw A C B) ∨
  (¬ M.Betw A B C ∧ ¬ M.Betw B A C ∧ M.Betw A C B)

def O4i : Prop := ∀ l ∈ M.lines, ∀ A B C : P, A ∉ l → B ∉ l → C ∉ l →
  M.SameSide l A B → M.SameSide l B C → M.SameSide l A C

def O4ii : Prop := ∀ l ∈ M.lines, ∀ A B C : P, A ∉ l → B ∉ l → C ∉ l →
  M.OppSide l A B → M.OppSide l B C → M.SameSide l A C

end IncOrder

open IncOrder in
theorem main :
    (∃ (P : Type) (_ : Finite P) (M : IncOrder P), Nat.card P = 3 ∧
      M.I1 ∧ M.I2 ∧ M.I3 ∧ M.O1 ∧ M.O3 ∧ M.O4i ∧ M.O4ii ∧ ¬ M.O2) ∧
    (∃ (P : Type) (_ : Finite P) (M : IncOrder P), Nat.card P = 3 ∧
      M.I1 ∧ M.I2 ∧ M.I3 ∧ M.O2 ∧ M.O3 ∧ M.O4i ∧ M.O4ii ∧ ¬ M.O1) ∧
    (∃ (P : Type) (_ : Finite P) (M : IncOrder P), Nat.card P = 9 ∧
      M.I1 ∧ M.I2 ∧ M.I3 ∧ M.O1 ∧ M.O2 ∧ M.O4i ∧ M.O4ii ∧ ¬ M.O3) := by
  sorry

end OMA.S_arxiv_2611_11443
