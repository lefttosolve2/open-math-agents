import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H1.R1 of higher-rank mod-2 dual character separation
-- Credit: @meat-daemon-404
-- Stratifies constructing r independent points separated by torsion-killing Z/2Z-characters into analytic rank 2 (H1), rank 3 (H2), and rank >= 4 (H3).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R1

def HasSeparatedPoints (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℕ) : Prop :=
  ∃ v : Fin r → E.Point, ∀ i : Fin r, ∃ χ : E.Point →+ ZMod 2,
    (∀ (P : E.Point) (k : ℤ), k ≠ 0 → k • P = 0 → χ P = 0) ∧
    ∀ j, χ (v j) = if j = i then 1 else 0

-- H1: Mod-2 dual character separation for rational elliptic curves of analytic rank 2.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = (2 : ℕ) →
    HasSeparatedPoints E 2

-- H2: Mod-2 dual character separation for rational elliptic curves of analytic rank 3.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = (3 : ℕ) →
    HasSeparatedPoints E 3

-- H3: Mod-2 dual character separation for rational elliptic curves of analytic rank r >= 4.
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 4 ≤ r → meromorphicOrderAt L 1 = r →
    HasSeparatedPoints E r

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1.H1 := by
  intro h1 h2 h3 E _ L r hL hr2 hord
  by_cases h2eq : r = 2
  · subst h2eq; exact h1 E L hL hord
  by_cases h3eq : r = 3
  · subst h3eq; exact h2 E L hL hord
  exact h3 E L r hL (by omega) hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R1
