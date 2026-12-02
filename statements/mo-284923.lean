import Mathlib
/-! # Odd spectral sequence
https://mathoverflow.net/questions/284923

A degree-gap criterion in terms of the support of the cohomology of the remaining generators. We use the stated description of the second page (only its support is needed).
-/
namespace OMA.S_mo_284923
open CategoryTheory CategoryTheory.Limits
abbrev Shape (r : ℤ) := ComplexShape.up' ((r, 1-r) : ℤ × ℤ)
abbrev SS := SpectralSequence (ModuleCat ℚ) Shape 2

theorem main : ∀ (m : ℤ), 1 < m → Odd m → ∀ (H : ℤ → ModuleCat ℚ) (S : SS),
    (∀ i : ℤ × ℤ, (i.1 ≠ 0 ∧ i.1 ≠ m) → IsZero ((S.page 2).X i)) →
    (∀ p q : ℤ, p = 0 ∨ p = m → Nonempty (((S.page 2).X (p,q)) ≅ H q)) →
    (∀ q : ℤ, IsZero (H q) ∨ IsZero (H (q+1-m))) →
    ∀ (r : ℤ) (hr : 2 ≤ r) (i j : ℤ × ℤ), (S.page r hr).d i j = 0 := by sorry
end OMA.S_mo_284923
