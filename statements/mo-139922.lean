import Mathlib

/-!
# Countable well-founded trees of prescribed rank

Joel David Hamkins, answer to *Hasse Diagrams of trees with height greater than omega squared*.
https://mathoverflow.net/a/139924

At a vertex labeled by an ordinal, attach one subtree for each smaller ordinal.
The vertices are finite paths of decreasing ordinals, stored in reverse order.
The empty path is the root, and a child adds one label to a path.
-/

namespace OMA.S_mo_139922

def Path (o : Ordinal) :=
  {xs : List o.ToType // xs.IsChain (· < ·)}

def root (o : Ordinal) : Path o := ⟨[], List.IsChain.nil⟩

def Child {o : Ordinal} (x y : Path o) : Prop :=
  ∃ a : o.ToType, x.val = a :: y.val

theorem main : ∀ o : Ordinal, Countable o.ToType →
    Countable (Path o) ∧
    (∀ y : Path o, ¬ Child (root o) y) ∧
    (∀ x : Path o, x ≠ root o → ∃! y : Path o, Child x y) ∧
    (∀ x : Path o, Relation.ReflTransGen Child x (root o)) ∧
    ∃ h : WellFounded (@Child o), (h.apply (root o)).rank = o := by
  sorry

end OMA.S_mo_139922
