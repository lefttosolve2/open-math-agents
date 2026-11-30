import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1.H3
-- Credit: @theopavlove

/-!
# Splitting the analytic-order step into its three genuinely distinct cases

The step says: for every elliptic curve `E / ℚ` and every meromorphic continuation `L` of its
L-series whose order at `s = 1` is neither `0` nor `1`, the 2-primary torsion of the
Tate--Shafarevich group of `E` is finite.

The order `meromorphicOrderAt L 1` lives in `WithTop ℤ`, so the guard `≠ 0, ≠ 1` admits three
families of continuations that need different inputs:

* a pole at `s = 1` (order `≤ -1`): excluded by holomorphy of the L-series at `s = 1`, an
  analytic input known over `ℚ` only through the modularity theorem (`H1`);
* the identically-zero case (order `⊤`, i.e. `L` vanishes on a punctured neighbourhood of `1`):
  this can only happen if `E.LSeries` vanishes everywhere on the half-plane of absolute
  convergence, so it is excluded by one nonvanishing value of the L-series there (`H2`);
* a zero of order at least `2` at `s = 1` (analytic rank at least `2`): the arithmetic core,
  where finiteness of the 2-primary Tate--Shafarevich group is the open input (`H3`).

`main` is pure `WithTop ℤ` case analysis: `H1` rules out poles, `H2` rules out `⊤`, and the two
guards of the step rule out `0` and `1`, leaving an integer order `≥ 2`, which is exactly the
hypothesis of `H3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1_H3_R1

/-- Holomorphy at `s = 1`: no meromorphic continuation of the L-series of an elliptic curve over
`ℚ` has a pole at `s = 1` (the order at `1` is nonnegative). Known over `ℚ` through the modularity
theorem, whose L-function is entire. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    0 ≤ meromorphicOrderAt L 1

/-- Finite order at `s = 1`: no meromorphic continuation of the L-series of an elliptic curve
over `ℚ` vanishes on a punctured neighbourhood of `s = 1` (the order at `1` is not `⊤`). It
suffices to exhibit one point of the half-plane `Re s > 3/2` at which the L-series itself is
nonzero, since a meromorphic function vanishing on an open set is identically zero. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤

/-- The arithmetic core: a zero of order at least `2` at `s = 1` (analytic rank at least `2`)
forces the 2-primary torsion of the Tate--Shafarevich group to be finite. This is the open
analytic-rank-at-least-two case of the finiteness of the 2-primary Tate--Shafarevich group. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ meromorphicOrderAt L 1 →
    Finite {x : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • x = 0}

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1.H3 := by
  intro h1 h2 h3 E hE L hL hne0 hne1
  have hnn : 0 ≤ meromorphicOrderAt L 1 := h1 E L hL
  have hT : meromorphicOrderAt L 1 ≠ ⊤ := h2 E L hL
  have h2le : 2 ≤ meromorphicOrderAt L 1 := by
    have hz : meromorphicOrderAt L 1 = (meromorphicOrderAt L 1).untop₀ :=
      (WithTop.coe_untop₀_of_ne_top hT).symm
    have hnn' : 0 ≤ (meromorphicOrderAt L 1).untop₀ := WithTop.untop₀_nonneg.mpr hnn
    have he0 : (meromorphicOrderAt L 1).untop₀ ≠ 0 := by
      intro hc
      exact hne0 (by rw [hz, hc, WithTop.coe_zero])
    have he1 : (meromorphicOrderAt L 1).untop₀ ≠ 1 := by
      intro hc
      exact hne1 (by rw [hz, hc, WithTop.coe_one])
    have hz2 : (2 : ℤ) ≤ (meromorphicOrderAt L 1).untop₀ := by omega
    rw [hz]
    exact WithTop.coe_le_coe.mpr hz2
  exact h3 E L hL h2le

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1_H3_R1
