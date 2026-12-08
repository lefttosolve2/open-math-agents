import Mathlib

/-!
# Bezout's theorem for non-proper intersections?

Source: https://mathoverflow.net/questions/130013
Credit: @SirMacke

The source: let `P₁, P₂, P₃, P₄ ∈ ℂ[z₁, z₂, z₃, z₄]` and suppose that, as a scheme,
`⋂ⱼ Z(Pⱼ)` is a 1-dimensional variety in `ℂ⁴` plus some embedded points. Is the number of
embedded points at most `∏ⱼ deg(Pⱼ)`?

Translation (scheme `Spec (R ⧸ I)` with `R = ℂ[z₁,…,z₄]`, `I = (P₁, P₂, P₃, P₄)`):
* the `Z(Pⱼ)` are hypersurfaces, so each `Pⱼ` is nonconstant (`0 < totalDegree`);
* "a 1-dimensional variety plus embedded points": `I` has a minimal prime, every minimal prime
  `p` of `I` has `dim R ⧸ p = 1`, the scheme is reduced at each minimal prime (the localization
  of `R ⧸ I` at `p` is reduced, so the 1-dimensional part is a variety, i.e. a reduced curve,
  possibly reducible), and every other (embedded) associated prime of `R ⧸ I` is a maximal ideal,
  i.e. a closed point of `ℂ⁴`;
* "the number of embedded points" is the number of associated primes of `R ⧸ I` that are not
  minimal primes of `I`;
* `deg` is the total degree.
The source also says a bound `O(∏ deg Pⱼ)` would be acceptable; the statement below is the
bound the source asks for first, `≤ ∏ deg Pⱼ`.
-/

namespace OMA.S_mo_130013

open MvPolynomial

theorem main : ∀ P : Fin 4 → MvPolynomial (Fin 4) ℂ,
    (∀ j, 0 < (P j).totalDegree) →
    (Ideal.span (Set.range P)).minimalPrimes.Nonempty →
    (∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin 4) ℂ ⧸ p) = 1) →
    (∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes,
      ∀ _ : p.IsPrime, IsReduced (Localization.AtPrime p ⧸
        (Ideal.span (Set.range P)).map (algebraMap _ (Localization.AtPrime p)))) →
    (∀ p ∈ associatedPrimes (MvPolynomial (Fin 4) ℂ)
        (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range P)),
      p ∉ (Ideal.span (Set.range P)).minimalPrimes → p.IsMaximal) →
    (associatedPrimes (MvPolynomial (Fin 4) ℂ)
        (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range P)) \
      (Ideal.span (Set.range P)).minimalPrimes).ncard ≤ ∏ j, (P j).totalDegree := by
  sorry

end OMA.S_mo_130013
