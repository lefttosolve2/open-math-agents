import Mathlib

/-!
# Is there an easy way to compute the maximum isotropic subspace over finite fields?

Source: https://mathoverflow.net/questions/322251
Credit: @marcusbuffett
-/

namespace OMA.S_mo_322251

open scoped BigOperators

open Matrix

def Isotropic {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (U : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, A.toBilin' x y = 0

def CanAdjoin {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (U : Submodule K (Fin n → K)) (v : Fin n → K) : Prop :=
  v ∉ U ∧ A.toBilin' v v = 0 ∧ ∀ x ∈ U, A.toBilin' x v = 0

/-- Greedily adjoining one orthogonal isotropic vector at a time computes the
maximum dimension. Rank is independently recoverable by counting zero outputs. -/
theorem main : ∀ {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) K), A.IsSymm →
    (∀ U, Isotropic A U → ∀ v, CanAdjoin A U v →
      Isotropic A (U ⊔ Submodule.span K {v}) ∧ U < U ⊔ Submodule.span K {v}) ∧
    (∀ U, Isotropic A U → (¬ ∃ v, CanAdjoin A U v) →
      ∀ W, Isotropic A W → Module.finrank K W ≤ Module.finrank K U) ∧
    A.rank = n - Nat.log (Fintype.card K) ((Finset.univ.filter (fun v => A *ᵥ v = 0)).card) := by
  sorry

end OMA.S_mo_322251
