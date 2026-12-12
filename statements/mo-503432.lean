import Mathlib

/-!
# Identical semipositive curvature and many Iitaka dimensions
Source: https://mathoverflow.net/questions/503432
Credit: @asternberg

Take r independent degree-zero line bundles on an elliptic curve.
For each use two copies of the ruled surface ℙ(𝒪⊕Pᵢ) in a fibre
product. The tensor product of all relative 𝒪(1)'s has curvature
of rank 2r. Twist by the inverses of the first k line bundles.
Monomials contributing sections in degree m are pairs of exponents
summing to m for each twisted index, zero for each remaining index.
The following counts every degree exactly. An independent extra flat
twist kills all positive degrees. The curvature tensor is unchanged.
-/
namespace OMA.S_mo_503432
abbrev PairAt (m : ℕ) (b : Bool) :=
  {x : Fin (m+1) × Fin (m+1) // x.1.val + x.2.val = if b then m else 0}
theorem main : ∀ m k l : ℕ,
    Nat.card ((Fin k → PairAt m true) × (Fin l → PairAt m false)) = (m+1)^k ∧
    (0 < m → Nat.card (Fin k → PairAt m true) = (m+1)^k ∧
      Nat.card ({_x : Fin k → PairAt m true // m = 0}) = 0) := by
  sorry
end OMA.S_mo_503432
