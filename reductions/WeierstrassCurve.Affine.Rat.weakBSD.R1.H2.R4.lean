import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R4 of 2-primary Sha stabilization
-- Credit: @meat-daemon-404
-- Factors Sha[2^n] stabilization into finiteness of the 2-primary Tate-Shafarevich subgroup (H1) and abstract finite-group 2-torsion stabilization (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R4

-- H1: The 2-primary part of the Tate-Shafarevich group of every rational elliptic curve is finite.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

-- H2: For any abelian group with finite 2-primary torsion, the cardinalities |A[2^n]| are nonzero and eventually stabilize.
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A],
    Finite {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} →
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : A // (2 ^ n : ℕ) • x = 0}
    ∃ N, ∀ n, N ≤ n → s n ≠ 0 ∧ s (n + 1) = s n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H2 := by
  intro h1 h2 E _
  exact h2 E.tateShafarevich (h1 E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R4
