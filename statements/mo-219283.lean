import Mathlib

/-! # Calculation in a group ring
https://mathoverflow.net/questions/219283

We test the first auxiliary equation with the allowed involution c = 1.
The equivalence records the unique normal forms in G₀. -/
namespace OMA.S_mo_219283
abbrev K := AlgebraicClosure (ZMod 2)
abbrev G (H : Type*) := Multiplicative (ZMod 2) × H

noncomputable def A {H : Type*} [Group H] [Finite H] {f : ℕ}
    (N : (Fin (2^f-1) × Fin f) ≃ H) (z : K) (k ν : ℕ) : MonoidAlgebra K (G H) :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun x =>
    if x.1 = 1 then let p := N.symm x.2;
                     (z^(2^ν))^(2^p.2.val) * (z ^ (2^p.2.val * k * p.1.val))⁻¹
    else 0)

noncomputable def invStar {H : Type*} [Group H] [Finite H] (a : MonoidAlgebra K (G H)) : MonoidAlgebra K (G H) :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun x => a.coeff x⁻¹)

theorem main : ∀ (f f₀ : ℕ), 1 < f → Odd f → 1 ≤ f₀ →
    ∀ (H : Type) [Group H] [Finite H] (σ τ : H) (N : (Fin (2^f-1) × Fin f) ≃ H),
    (∀ i j, N (i,j) = τ^i.val * σ^j.val) → σ^f = 1 → τ^(2^f-1) = 1 →
    σ⁻¹ * τ * σ = τ^(2^f₀) → ∀ z : K, IsPrimitiveRoot z (2^f-1) →
    LinearIndependent (ZMod 2) (fun j : Fin f => z^(2^j.val)) →
    ∀ k < 2^f-1, ∀ ν : ℕ, invStar (A N z k ν) ≠ A N z (2^f-1-k) ν := by sorry
end OMA.S_mo_219283
