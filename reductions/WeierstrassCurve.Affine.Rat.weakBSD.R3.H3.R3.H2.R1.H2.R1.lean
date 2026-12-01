import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the imaginary quadratic base-change Mordell-Weil rank equality
`rank E(K) = rank E(Q) + rank E^(d)(Q)` into its two cardinal inequalities:
- `H1`: Lower bound `rank E(Q) + rank E^(d)(Q) <= rank E(K)` from disjointness of the `+1` and `-1`
  Galois eigenspaces up to 2-torsion.
- `H2`: Upper bound `rank E(K) <= rank E(Q) + rank E^(d)(Q)` from the trace/anti-trace decomposition
  `2P = (P + sigma(P)) + (P - sigma(P))`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1_H2_R1

/-- Lower bound on the Mordell-Weil rank of `E` over the imaginary quadratic field `K = Q(sqrt d)`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (d : ℤ) (K : Type)
    [Field K] [NumberField K] [DecidableEq K], d < 0 → Module.finrank ℚ K = 2 →
    (∃ r : K, r ^ 2 = (d : K)) →
    Module.rank ℤ E.«toAffine».Point +
      Module.rank ℤ (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).«toAffine».Point ≤
    Module.rank ℤ (E.baseChange K).«toAffine».Point

/-- Upper bound on the Mordell-Weil rank of `E` over the imaginary quadratic field `K = Q(sqrt d)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (d : ℤ) (K : Type)
    [Field K] [NumberField K] [DecidableEq K], d < 0 → Module.finrank ℚ K = 2 →
    (∃ r : K, r ^ 2 = (d : K)) →
    Module.rank ℤ (E.baseChange K).«toAffine».Point ≤
    Module.rank ℤ E.«toAffine».Point +
      Module.rank ℤ (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).«toAffine».Point

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H2 := by
  intro hle hge E _ d K _ _ _ hd hdeg hs
  exact le_antisymm (hge E d K hd hdeg hs) (hle E d K hd hdeg hs)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1_H2_R1
