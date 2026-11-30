import Mathlib

/-! Source: https://mathoverflow.net/questions/389546 -/

namespace OMA.S_mo_389546

/-- A coloring on a subset that extends to a proper three-coloring. -/
def Restrictions {V : Type*} (G : SimpleGraph V) (A : Set V) :=
  {c : A → Fin 3 // ∃ k : G.Coloring (Fin 3), ∀ a : A, k a = c a}

/-- Three-coloring restrictions across a separator vertex with at most two neighbors are independent. -/
theorem main : ∀ {V : Type*} (G : SimpleGraph V) (A B : Set V) (v u w : V)
    (L R : Set V),
    A ⊆ L → B ⊆ R → Disjoint L R → v ∉ L → v ∉ R →
    (∀ x, x ∈ L ∨ x ∈ R ∨ x = v) →
    (∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) →
    (∀ x, G.Adj v x → x = u ∨ x = w) →
    ∀ a : Restrictions G A, ∀ b : Restrictions G B,
      ∃ c : Restrictions G (A ∪ B),
        (∀ x : A, c.val ⟨x, Or.inl x.property⟩ = a.val x) ∧
        (∀ y : B, c.val ⟨y, Or.inr y.property⟩ = b.val y) := by sorry

end OMA.S_mo_389546
