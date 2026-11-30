import Mathlib

/-! Source: https://mathoverflow.net/questions/285694 -/

namespace OMA.S_mo_285694

open scoped BigOperators

/-- An edge of the complete graph is an unordered pair of distinct vertices. -/
abbrev Edge (n : ℕ) := { e : Finset (Fin n) // e.card = 2 }

/-- Relabel the two endpoints of an edge. -/
instance (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Edge n) where
  smul σ e := ⟨e.val.map σ.toEmbedding, by simpa using e.property⟩
  one_smul e := by
    apply Subtype.ext
    change e.val.map (Function.Embedding.refl (Fin n)) = e.val
    exact Finset.map_refl
  mul_smul σ τ e := by
    apply Subtype.ext
    change e.val.map (σ * τ).toEmbedding =
      (e.val.map τ.toEmbedding).map σ.toEmbedding
    rw [Finset.map_map]
    rfl

/-- An edge coloring uses named colors. -/
def Coloring (n C : ℕ) := Edge n → Fin C

/-- Relabeling vertices transports the edge colors by the inverse permutation. -/
instance (n C : ℕ) : MulAction (Equiv.Perm (Fin n)) (Coloring n C) where
  smul σ f := fun e => f (σ⁻¹ • e)
  one_smul f := by
    funext e
    change f ((1 : Equiv.Perm (Fin n))⁻¹ • e) = f e
    simp
  mul_smul σ τ f := by
    funext e
    change f ((σ * τ)⁻¹ • e) = f (τ⁻¹ • (σ⁻¹ • e))
    rw [mul_inv_rev, mul_smul]

/-- Number of cycles of the permutation induced on two-element subsets by σ. -/
noncomputable def edgeCycles (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Edge n))
/-- Count the induced edge cycles by averaging the numbers of fixed pairs over powers of σ. -/
noncomputable def countCycles (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (∑ τ : Subgroup.zpowers σ, Nat.card (MulAction.fixedBy (Edge n) τ.val)) /
    Nat.card (Subgroup.zpowers σ)

/-- Count edge colorings of the unlabeled complete graph by averaging over vertex permutations. For each permutation, the exponent of the color count is the average number of unordered pairs fixed by its powers. -/
theorem main : ∀ n C : ℕ,
  Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Coloring n C)) =
    (∑ σ : Equiv.Perm (Fin n), C ^ countCycles n σ) / n.factorial := by sorry

end OMA.S_mo_285694
