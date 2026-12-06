import Mathlib

/-!
# Homology of the two tensor squares: a rank-one counterexample
https://mathoverflow.net/questions/467718

Over R=k take F₁=F₀=k, d₁=id, d₀=0. Use k ⊗ k = k. Below are coordinate models of the finite total chain spaces (direct sum over all degrees), ordered 00,01,10,11. For the ordinary square the index set labels the two pairs of consecutive degrees independently; for the periodic square a single index labels the pair of consecutive total degrees. The homology quotient is the cycles modulo boundaries.
-/
namespace OMA.S_mo_467718

abbrev Chains (A : Type) (k : Type) := (A → k) × (A → k) × (A → k) × (A → k)

variable (k : Type) [Field k]

noncomputable def down (i : ℕ) : (Fin i → k) →ₗ[k] (Fin i → k) where
  toFun f j := if h : j.val+1 < i then f ⟨j.val+1,h⟩ else 0
  map_add' f g := by ext j; by_cases h : j.val+1 < i <;> simp [h]
  map_smul' c f := by ext j; by_cases h : j.val+1 < i <;> simp [h]

noncomputable def differential {A : Type} (s : (A → k) →ₗ[k] (A → k)) : Chains A k →ₗ[k] Chains A k where
  toFun x := (x.2.1 + x.2.2.1, s x.2.2.2, -s x.2.2.2, 0)
  map_add' x y := by ext <;> simp <;> abel
  map_smul' c x := by ext <;> simp [mul_add]

noncomputable def unfoldedTensor (i : ℕ) : Chains (Fin i × Fin i) k →ₗ[k] Chains (Fin i × Fin i) k := differential k LinearMap.id
noncomputable def periodicTensor (i : ℕ) : Chains (Fin i) k →ₗ[k] Chains (Fin i) k := differential k (down k i)

abbrev H {V : Type} [AddCommGroup V] [Module k V] (D : V →ₗ[k] V) := D.ker ⧸ (D.range.comap D.ker.subtype)

theorem main : ∀ (k : Type) [Field k] (C N : ℕ), ∃ i : ℕ, N < i ∧
    Module.finrank k (H k (unfoldedTensor k i)) + C < i * Module.finrank k (H k (periodicTensor k i)) := by sorry
end OMA.S_mo_467718
