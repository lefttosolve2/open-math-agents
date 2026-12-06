import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R4 of absence of 2-divisible chains in Sha(E)
-- Credit: @meat-daemon-404
-- Factors absence of infinite 2-divisible chains in Sha(E) into finiteness of Sha(E)[2^infty] (H1) and an abstract finite 2-primary torsion lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R4

-- H1: The 2-primary part of the Tate-Shafarevich group of every rational elliptic curve is finite.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

-- H2: Abstract abelian group lemma: finite 2-primary torsion rules out any nonzero 2-divisible chain.
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A],
    Finite {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} →
    ¬ ∃ x : ℕ → A, x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n + 1) = x n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.H2 := by
  intro h1 h2 E _
  exact h2 E.tateShafarevich (h1 E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R4
