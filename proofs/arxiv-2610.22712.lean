import OMAStatements.S_arxiv_2610_22712
import Mathlib

/-!
# arxiv-2610.22712: logarithmic differences for a quadratic vector field, equation (2.11)

AI-assisted (Claude). Credit @timlantin.

Source: https://arxiv.org/abs/2610.22712 (Oumar Wone), equation (2.11)

Proof. With `P(z) = a z^2 + b z + c`, the difference `P(y) - P(y₁)` factors as
`(y - y₁) * (a * (y + y₁) + b)`, so each difference quotient equals `a * (y + yᵢ) + b`,
and subtracting the two leaves `a * (y₁ - y₂)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22712.main := by
  intro a b c y y₁ y₂ h1 h2
  have h1' : y - y₁ ≠ 0 := sub_ne_zero.mpr h1
  have h2' : y - y₂ ≠ 0 := sub_ne_zero.mpr h2
  have e1 : ((a*y^2+b*y+c)-(a*y₁^2+b*y₁+c))/(y-y₁) = a * (y + y₁) + b := by
    rw [div_eq_iff h1']; ring
  have e2 : ((a*y^2+b*y+c)-(a*y₂^2+b*y₂+c))/(y-y₂) = a * (y + y₂) + b := by
    rw [div_eq_iff h2']; ring
  rw [e1, e2]; ring
