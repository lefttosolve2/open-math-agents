import Mathlib

/-!
# Domains whose simple extensions R[u] are all flat are Prufer
Source: https://mathoverflow.net/questions/296768
The asker: R is an integral domain with fraction field K such that for every u in K the subring
R[u] of K is a flat R-module. Is R a Prufer domain?
Claim below: yes. A domain is Prufer iff its localization at every prime ideal is a valuation
ring (a standard characterization); we prove exactly that.
-/

namespace OMA.S_mo_296768

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K],
    (∀ u : K, Module.Flat R (Algebra.adjoin R {u})) →
    ∀ (P : Ideal R) [P.IsPrime], ValuationRing (Localization.AtPrime P) := by
  sorry

end OMA.S_mo_296768
