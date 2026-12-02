import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1
import Mathlib

-- Credit: @LiJiaHua1024

/-!
Split the rational two-isogeny case `y² = x³ + A*x² + B*x` (with `B ≠ 0` and
nonsquare discriminant `A² - 4*B`) by the sign of `A² - 4*B`, which separates
curves with two real connected components (`0 < A² - 4*B`, where the residual
quadratic splits over a real quadratic field) from curves with one real
connected component (`A² - 4*B < 0`, where it splits over an imaginary
quadratic field). Since `0` is a rational square, the boundary `A² - 4*B = 0`
is excluded by the nonsquare hypothesis.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R2

open WeierstrassCurve WeierstrassCurve.Affine

/-- Bounded 2-primary Sha exponent when the nonsquare residual discriminant
`A² - 4*B` is strictly positive (two real connected components). -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (r : ℚ),
    r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0 →
    let A := 3*r + E.b₂/4
    let B := 3*r^2 + (E.b₂/2)*r + E.b₄/2
    B ≠ 0 → ¬ IsSquare (A^2 - 4*B) → 0 < A^2 - 4*B →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

/-- Bounded 2-primary Sha exponent when the nonsquare residual discriminant
`A² - 4*B` is strictly negative (one real connected component). -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (r : ℚ),
    r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0 →
    let A := 3*r + E.b₂/4
    let B := 3*r^2 + (E.b₂/2)*r + E.b₄/2
    B ≠ 0 → ¬ IsSquare (A^2 - 4*B) → A^2 - 4*B < 0 →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1.H2 := by
  intro hpos hneg E _ r hr
  dsimp only
  intro hB hdisc
  rcases lt_trichotomy ((3*r + E.b₂/4)^2 - 4*(3*r^2 + (E.b₂/2)*r + E.b₄/2)) 0 with hlt | heq | hgt
  · exact hneg E r hr hB hdisc hlt
  · exact False.elim (hdisc ⟨0, by rw [heq, mul_zero]⟩)
  · exact hpos E r hr hB hdisc hgt

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R2
