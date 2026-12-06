import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H2.R1 of finiteness of Sha(E)[2^n] over Q
-- Credit: @meat-daemon-404
-- Factors finiteness of Sha(E)[2^n] for all n into finiteness of 2-torsion Sha(E)[2] (H1) and the abstract abelian-group 2-torsion induction lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H2_R1

-- H1: The 2-torsion subgroup Sha(E)[2] is finite for every rational elliptic curve.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

-- H2: Abstract abelian group lemma: finite 2-torsion implies finite 2^n-torsion for every n.
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A],
    Finite {x : A // (2 : ℕ) • x = 0} →
    ∀ n : ℕ, Finite {x : A // (2 ^ n : ℕ) • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2.H2 := by
  intro h1 h2 E _ n
  exact h2 E.tateShafarevich (h1 E) n

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H2_R1
