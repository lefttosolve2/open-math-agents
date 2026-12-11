import Mathlib

/-!
# morphism flat and relations

Source: https://mathoverflow.net/questions/151545
Credit: @SirMacke

The source: let `I = ⟨f₁, …, f_r⟩` be an ideal of `K[x₁, …, xₙ, t₁, …, t_m]`. The morphism
`π : V(I) ⊆ K^{n+m} → K^m`, `π(x, t) = t`, is flat (at `t = 0`) iff every relation
`g(x) = (g₁(x), …, g_r(x))` between the `fᵢ(x, 0)` (i.e. `∑ gᵢ(x) fᵢ(x, 0) = 0`) extends to a
relation `g(x, t)` between the `fᵢ(x, t)`. "Is this true?"

Conventions chosen (standard reading):
* `K[x, t]` is written as `K[t][x]`, i.e. `MvPolynomial (Fin n) R` with `R = K[t₁, …, t_m]`;
  this is canonically isomorphic to `K[x₁, …, xₙ, t₁, …, t_m]` and makes `π` the structure map
  `Spec (K[x,t]/I) → Spec K[t]`.
* "`π` is flat at `t = 0`" is read scheme-theoretically: for every point of `V(I)` lying over the
  origin `t = 0` (a prime `Q` of `K[x,t]/I` whose contraction to `K[t]` is the maximal ideal
  `𝔪 = (t₁, …, t_m)`), the local ring at `Q` is flat over `K[t]`.
* "`g(x, t)` extends `g(x)`" means `g(x, 0) = g(x)`; setting `t = 0` is `MvPolynomial.map` of
  `constantCoeff : K[t] → K` (evaluation at `t = 0`).

The statement asserts the equivalence as posed.
-/

namespace OMA.S_mo_151545

open MvPolynomial

theorem main :
    ∀ (K : Type*) [Field K] (n m r : ℕ)
    (f : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin m) K)),
    (∀ Q : PrimeSpectrum
          (MvPolynomial (Fin n) (MvPolynomial (Fin m) K) ⧸ Ideal.span (Set.range f)),
        Q.asIdeal.comap (algebraMap (MvPolynomial (Fin m) K)
            (MvPolynomial (Fin n) (MvPolynomial (Fin m) K) ⧸ Ideal.span (Set.range f))) =
          RingHom.ker (constantCoeff : MvPolynomial (Fin m) K →+* K) →
        Module.Flat (MvPolynomial (Fin m) K) (Localization.AtPrime Q.asIdeal)) ↔
    (∀ g : Fin r → MvPolynomial (Fin n) K,
        ∑ i, g i * MvPolynomial.map constantCoeff (f i) = 0 →
        ∃ G : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin m) K),
          ∑ i, G i * f i = 0 ∧ ∀ i, MvPolynomial.map constantCoeff (G i) = g i) := by
  sorry

end OMA.S_mo_151545
