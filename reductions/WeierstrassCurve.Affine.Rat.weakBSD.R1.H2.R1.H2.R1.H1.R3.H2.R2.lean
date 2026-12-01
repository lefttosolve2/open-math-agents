import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R3.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits finiteness of the Tate-Shafarevich group over an imaginary quadratic Heegner field `K`
into two classical ingredients of Kolyvagin's argument:
- `H1`: Uniform annihilation of `Sha(E/K)` by a positive integer `N` (Euler system and
  Gross-Zagier index bound).
- `H2`: Finiteness of the `N`-torsion subgroup of `Sha(E/K)` for every positive integer `N`
  (`N`-descent / weak Mordell-Weil over `K`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H2_R2

open WeierstrassCurve WeierstrassCurve.Affine NumberField
open scoped Classical

/-- Uniform exponent annihilation of `Sha(E/K)` under the Heegner analytic-rank-1 hypothesis. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ) (L L₁ : ℂ → ℂ), d < 0 →
    (∀ p : ℕ, p.Prime →
      p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
      ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) →
    HasseWeil.HasMeromorphicContinuation E L →
    HasseWeil.HasMeromorphicContinuation
      (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ →
    meromorphicOrderAt L 1 + meromorphicOrderAt L₁ 1 = 1 →
    ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → (∃ r : K, r ^ 2 = (d : K)) →
      ∃ N : ℕ, 0 < N ∧ ∀ x : WeierstrassCurve.Affine.tateShafarevich (E⁄K), N • x = 0

/-- Finiteness of the `N`-torsion of `Sha(E/K)` for every positive integer `N`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] (N : ℕ), 0 < N →
    Finite {x : WeierstrassCurve.Affine.tateShafarevich (E⁄K) // N • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 E _ d L L₁ hd hheeg hL hL₁ hord K _ _ hfin hr
  obtain ⟨N, hN, hkill⟩ := h1 E d L L₁ hd hheeg hL hL₁ hord K hfin hr
  haveI : Finite {x : WeierstrassCurve.Affine.tateShafarevich (E⁄K) // N • x = 0} :=
    h2 E K N hN
  exact Finite.of_injective
    (fun x : WeierstrassCurve.Affine.tateShafarevich (E⁄K) =>
      (⟨x, hkill x⟩ : {x : WeierstrassCurve.Affine.tateShafarevich (E⁄K) // N • x = 0}))
    (fun _ _ h => congrArg (fun p => p.1) h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H2_R2
