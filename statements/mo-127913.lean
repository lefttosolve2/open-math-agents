import Mathlib

/-! Source: https://mathoverflow.net/questions/127913 -/

namespace OMA.S_mo_127913

def visitsAll {I : Type*} (X : Equiv.Perm I) : Prop :=
  ∀ i j, ∃ n : ℕ, (X ^ n) i = j

def switchesParity {I : Type*} (X : Equiv.Perm (I ⊕ I)) : Prop :=
  (∀ i : I, ∃ j : I, X (Sum.inl i) = Sum.inr j) ∧
  (∀ i : I, ∃ j : I, X (Sum.inr i) = Sum.inl j)

def alternate {I : Type*} (f σ : Equiv.Perm I) : Equiv.Perm (I ⊕ I) :=
  (Equiv.sumCongr f (f.symm.trans σ)).trans (Equiv.sumComm I I)

/-- Parity-reversing cyclic solutions are enumerated by a bijection between the parity classes and a cycle on the even class. -/
theorem main : ∀ {m : ℕ} (A B X : Equiv.Perm (Fin m ⊕ Fin m)),
    (visitsAll X ∧ switchesParity X ∧ X * A * X = B) ↔
      ∃ f σ : Equiv.Perm (Fin m), visitsAll σ ∧ X = alternate f σ ∧
        (A * alternate f σ)^2 = A * B := by sorry

end OMA.S_mo_127913
