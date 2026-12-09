import Mathlib

/-!
# Disjoint common partial transversals of prescribed sizes

Source: https://mathoverflow.net/questions/472465
Credit: @Chihiro-g

Represent each requested set by its ordered slots. Injectivity across all slots
expresses disjointness. Within one color the representatives must use different
rows and different columns.

The criterion uses only the matrix of intersection cardinalities. Try one
permutation of the columns for each color. For a set U of slots and a set H of
color-row pairs, count the available color-row pairs and the total capacity
of the distinct cells reached from H. The two counts together must cover U
and H. This is a finite system of numerical inequalities for arbitrary sizes.
-/

namespace OMA.S_mo_472465

abbrev Slots {m : ℕ} (k : Fin m → ℕ) := (c : Fin m) × Fin (k c)

def HasPacking {I S : Type*} (A B : I → Finset S) {m : ℕ} (k : Fin m → ℕ) : Prop :=
  ∃ x : Slots k → S, Function.Injective x ∧
    ∀ c, ∃ i j : Fin (k c) → I, Function.Injective i ∧ Function.Injective j ∧
      ∀ d, x ⟨c, d⟩ ∈ A (i d) ∧ x ⟨c, d⟩ ∈ B (j d)

def CutTest {I : Type*} [Fintype I] [DecidableEq I] (cap : I × I → ℕ)
    {m : ℕ} (k : Fin m → ℕ) : Prop :=
  ∃ π : Fin m → Equiv.Perm I, ∀ (U : Finset (Slots k)) (H : Finset (Fin m × I)),
    U.card + H.card ≤
      (H ∪ (U.image Sigma.fst ×ˢ (Finset.univ : Finset I))).card +
      ∑ p ∈ H.image (fun r => (r.2, π r.1 r.2)), cap p

theorem main :
    ∀ {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]
      (A B : I → Finset S) {m : ℕ} (k : Fin m → ℕ),
    Pairwise (fun i j => Disjoint (A i) (A j)) →
    Pairwise (fun i j => Disjoint (B i) (B j)) →
    (HasPacking A B k ↔ CutTest (fun p => (A p.1 ∩ B p.2).card) k) := by
  sorry

end OMA.S_mo_472465
