import Mathlib

/-!
# Elliptic curves with potential good reduction over a prescribed extension

Source: https://mathoverflow.net/questions/223510
Credit: @SirMacke

Setting of the source: `K/ℚ` quadratic, `p ≥ 3` a rational prime, `𝔭` a prime of `K` above `p`,
`E/ℚ` an elliptic curve viewed over `K` with `v_𝔭(j(E)) ≥ 0`, under the stated assumptions:
`E/ℚ` has no `ℚ`-rational torsion point of prime order, and `E` has a `K`-rational point of
order `3`, `5` or `7`. (The source adds that one *may* assume `K` has class number one "if that
helps"; that optional extra hypothesis is not imposed here.)

Question: can one choose `K'/K` finite and normal with `gcd(p, [K' : K]) = 1` such that `E`
has good reduction at every prime `𝔓` of `K'` above `𝔭`? We state the affirmative answer.

Good reduction at a prime `𝔓` (Silverman, AEC VII.5): some Weierstrass model of `E` over `K'`
(obtained by an admissible change of variables) has `𝔓`-integral coefficients and discriminant a
`𝔓`-adic unit; equivalently the minimal model at `𝔓` has unit discriminant.
-/

namespace OMA.S_mo_223510

open NumberField IsDedekindDomain

/-- `W` has good reduction at the height-one prime `v` of the Dedekind domain `R` with fraction
field `L`: some change of variables over `L` gives a `v`-integral Weierstrass equation whose
discriminant is a `v`-adic unit. -/
def HasGoodReductionAt {R L : Type*} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (v : HeightOneSpectrum R) (W : WeierstrassCurve L) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange L,
    v.valuation L (C • W).a₁ ≤ 1 ∧ v.valuation L (C • W).a₂ ≤ 1 ∧
    v.valuation L (C • W).a₃ ≤ 1 ∧ v.valuation L (C • W).a₄ ≤ 1 ∧
    v.valuation L (C • W).a₆ ≤ 1 ∧ v.valuation L (C • W).Δ = 1

open scoped Classical in
theorem main :
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (p : ℕ), p.Prime → 3 ≤ p →
    ∀ (𝔭 : HeightOneSpectrum (𝓞 K)), (p : 𝓞 K) ∈ 𝔭.asIdeal →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      -- `v_𝔭(j(E)) ≥ 0`
      𝔭.valuation K (algebraMap ℚ K E.j) ≤ 1 →
      -- `E/ℚ` has no `ℚ`-rational torsion point of prime order
      (∀ P : E.toAffine.Point, ¬ (addOrderOf P).Prime) →
      -- `E` has a `K`-rational point of order `3`, `5` or `7`
      (∃ P : WeierstrassCurve.Affine.Point (E.map (algebraMap ℚ K)),
        addOrderOf P = 3 ∨ addOrderOf P = 5 ∨ addOrderOf P = 7) →
      ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K'),
        FiniteDimensional K K' ∧ Normal K K' ∧ Nat.Coprime p (Module.finrank K K') ∧
        ∀ 𝔓 : HeightOneSpectrum (𝓞 K'),
          Ideal.map (algebraMap (𝓞 K) (𝓞 K')) 𝔭.asIdeal ≤ 𝔓.asIdeal →
          HasGoodReductionAt 𝔓 (E.map (algebraMap ℚ K')) := by
  sorry

end OMA.S_mo_223510
