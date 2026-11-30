import Mathlib

/-!
# Agreement of the two simple ℓ-root formulas

https://mathoverflow.net/questions/485701
Hernandez and Jimbo, Asymptotic representations and Drinfeld rational fractions.
Young, Quantum loop algebras and ℓ-root operators.

The formula is given coordinatewise, with c = Cⱼᵢ and d = dⱼ. Symmetry
makes Bᵢⱼ = dⱼ Cⱼᵢ. For a multiple bond the normalization gives dⱼ = 1.
The displayed rational functions agree at the same spectral parameter a.
-/

namespace OMA.S_mo_485701

noncomputable def factor (q x : RatFunc ℂ) (n : ℤ) : RatFunc ℂ := 1 - q ^ n * x

noncomputable def weight (q x : RatFunc ℂ) (d shift : ℤ) : RatFunc ℂ :=
  q ^ d * (factor q x (shift - d) / factor q x (shift + d))

noncomputable def monomial (q x : RatFunc ℂ) (d c : ℤ) : RatFunc ℂ :=
  if c = 2 then weight q x d d * weight q x d (-d)
  else if c = -1 then (weight q x d 0)⁻¹
  else if c = -2 then (weight q x d 1)⁻¹ * (weight q x d (-1))⁻¹
  else if c = -3 then (weight q x d 2)⁻¹ * (weight q x d 0)⁻¹ *
    (weight q x d (-2))⁻¹
  else 1

theorem main : ∀ (q a : ℂ) (d c : ℤ), q ≠ 0 → a ≠ 0 → 0 < d →
    (c = 2 ∨ c = 0 ∨ c = -1 ∨ c = -2 ∨ c = -3) →
    (c < -1 → d = 1) →
    let Q := RatFunc.C q
    let x := RatFunc.C a * RatFunc.X
    monomial Q x d c = weight Q x (d * c) 0 := by
  sorry

end OMA.S_mo_485701
