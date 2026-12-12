import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Minimum circuit bases of 3-uniform hypergraphs

Source https://mathoverflow.net/questions/353013 by anthony mann.
Formalization and proof by @kimihiro64.

The general algorithmic question has a hardness answer. Given a family
of distinct triples on N = n + 3 vertices, append a cycle of N new
vertices, and join its j-th edge to old vertex j. From ANY minimum
total Hamming weight basis of the new binary incidence kernel, the test
in the theorem decides Exact Cover by 3-Sets. A vector passing the test
also returns the actual cover on restriction to the old edges.

This states the explicit one-call reduction and size bounds. With the
standard NP-completeness of X3C (Garey and Johnson, SP2), a polynomial
basis algorithm would imply P = NP. The theorem does not formalize that
external result or assert a separation of complexity classes.
-/

open Set Submodule
noncomputable section
namespace OMA.S_mo_353013

abbrev Bit := ZMod 2

def weight {E : Type*} [Fintype E] (x : E → Bit) : ℕ :=
  ∑ e, (x e).val

def total {E : Type*} [Fintype E] (B : Finset (E → Bit)) : ℕ :=
  ∑ x ∈ B, weight x

def Generates {E : Type*} (C : (E → Bit) → Prop) (B : Finset (E → Bit)) : Prop :=
  (∀ x ∈ B, C x) ∧ ∀ x, C x → x ∈ Submodule.span Bit (B : Set (E → Bit))

def IsBasisOf {E : Type*} (C : (E → Bit) → Prop) (B : Finset (E → Bit)) : Prop :=
  Generates C B ∧ LinearIndependent Bit (fun x : B => (x : E → Bit))

def Optimal {E : Type*} [Fintype E] (C : (E → Bit) → Prop)
    (B : Finset (E → Bit)) : Prop :=
  IsBasisOf C B ∧ ∀ A, IsBasisOf C A → total B ≤ total A

def Circuit {V E : Type*} [DecidableEq V] [Fintype E] (T : E → Finset V)
    (x : E → Bit) : Prop :=
  ∀ v, (∑ e, if v ∈ T e then x e else 0) = 0

def ExactCover {V E : Type*} [DecidableEq V] (T : E → Finset V) : Prop :=
  ∃ s : Finset E, ∀ v, (s.filter fun e => v ∈ T e).card = 1

def augmented {n : ℕ} {E : Type*} (T : E → Finset (Fin (n + 3))) :
    E ⊕ Fin (n + 3) → Finset (Fin (n + 3) ⊕ Fin (n + 3))
  | .inl e => (T e).image Sum.inl
  | .inr j => {Sum.inl j, Sum.inr j, Sum.inr (finRotate (n + 3) j)}

theorem main :
    ∀ (n : ℕ) (E : Type*) [Fintype E] (T : E → Finset (Fin (n + 3))),
      Function.Injective T → (∀ e, (T e).card = 3) →
      Function.Injective (augmented T) ∧
      (∀ e, (augmented T e).card = 3) ∧
      Fintype.card (Fin (n + 3) ⊕ Fin (n + 3)) = 2 * (n + 3) ∧
      Fintype.card (E ⊕ Fin (n + 3)) = Fintype.card E + (n + 3) ∧
      (∃ B, Optimal (Circuit (augmented T)) B) ∧
      ∀ B, Optimal (Circuit (augmented T)) B →
        B.card ≤ Fintype.card E + (n + 3) ∧
        (ExactCover T ↔ ∃ x ∈ B, x (.inr 0) ≠ 0 ∧ 3 * weight x ≤ 4 * (n + 3)) ∧
        ∀ x ∈ B, x (.inr 0) ≠ 0 → 3 * weight x ≤ 4 * (n + 3) →
          ∀ v, ((Finset.univ.filter fun e : E => x (.inl e) ≠ 0).filter
            fun e => v ∈ T e).card = 1 := by sorry

end OMA.S_mo_353013
end
