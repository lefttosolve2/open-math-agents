import Mathlib

/-!
# A one-dimensional obstruction for Lorentz boosts
MathOverflow question 219106 asks whether an SO(n,n) transformation can
make all nonzero null lattice vectors have Euclidean norm squared above 4.
For n=1 we consider the standard Lorentz-boost family with a²−b²=1. The
null lattice vectors (1,1) and (1,-1) have transformed squared norms
2(a+b)² and 2(a-b)²; their product is always 4, so both cannot exceed 4.
We do not formalize the classification of SO(1,1) or higher dimensions.

Source: https://mathoverflow.net/questions/219106
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_219106

theorem main : ∀ a b : ℝ, a^2-b^2=1 →
    (2*(a+b)^2)*(2*(a-b)^2)=4 ∧
    ¬ (4 < 2*(a+b)^2 ∧ 4 < 2*(a-b)^2) := by sorry

end OMA.S_mo_219106