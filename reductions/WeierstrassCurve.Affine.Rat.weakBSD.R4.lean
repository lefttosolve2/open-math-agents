import FormalConjectures.Millennium.BSD

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R4 of Weak BSD over Q
-- Credit: @meat-daemon-404
-- Rank-stratified decomposition: Wiles-BCDT modularity (H1), Gross-Zagier-Kolyvagin rank <= 1 (H2), and higher rank >= 2 (H3).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4

open WeierstrassCurve.Affine HasseWeil

-- H1: Modularity / Hasse-Weil meromorphic continuation of L(E, s) for every elliptic curve over Q (Wiles, BCDT).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

-- H2: Weak BSD order equality for rational elliptic curves of algebraic rank <= 1 (Gross-Zagier, Kolyvagin).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point ≤ 1 →
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

-- H3: Weak BSD order equality for rational elliptic curves of algebraic rank >= 2.
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

theorem main : H1 → H2 → H3 → type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro h1 h2 h3 E hE
  obtain ⟨L, hL⟩ := h1 E
  refine ⟨L, hL, ?_⟩
  by_cases hle : Module.finrank ℤ E.Point ≤ 1
  · exact h2 E L hL hle
  · exact h3 E L hL (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4
