import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the finiteness of the 2-torsion subgroup of the Tate-Shafarevich
group over `ℚ` by the rational 2-torsion structure of the elliptic curve:
H1: rational elliptic curves with a nontrivial rational 2-torsion point
    (`∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0`), where descent via a rational
    2-isogeny and its dual bounds the 2-Selmer group inside rational square
    classes unramified outside primes of bad reduction;
H2: rational elliptic curves with trivial rational 2-torsion
    (`∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0`), where 2-descent embeds the
    2-Selmer group into the cubic etale algebra of the irreducible 2-division
    polynomial. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R2

/-- Finiteness of the 2-torsion of the Tate-Shafarevich group for curves with nontrivial rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0) →
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Finiteness of the 2-torsion of the Tate-Shafarevich group for curves with trivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ Q : E.Point, (2 : ℕ) • Q = 0 → Q = 0) →
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H2 := by
  intro h1 h2 E hE
  by_cases h2t : ∃ Q : E.Point, Q ≠ 0 ∧ (2 : ℕ) • Q = 0
  · exact h1 E h2t
  · refine h2 E (fun Q hQ => ?_)
    by_contra hne
    exact h2t ⟨Q, hne, hQ⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R2
