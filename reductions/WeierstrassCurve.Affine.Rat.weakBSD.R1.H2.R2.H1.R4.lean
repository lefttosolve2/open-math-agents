import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R4 of uniform bound on |Sha(E)[2^n]|
-- Credit: @meat-daemon-404
-- Factors the uniform bound on |Sha(E)[2^n]| into finiteness of the 2-primary Sha subgroup (H1) and an abstract finite 2-primary torsion bound lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R4

-- H1: The 2-primary part of the Tate-Shafarevich group of every rational elliptic curve is finite.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

-- H2: Abstract abelian group lemma: finite 2-primary torsion implies |A[2^n]| is uniformly bounded in n.
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A],
    Finite {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} →
    ∃ B, ∀ n, Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≤ B

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2.H1 := by
  intro h1 h2 E _
  exact h2 E.tateShafarevich (h1 E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R4
