import Mathlib

/-!
# Decomposition group vs Galois group of completed extensions for higher-height primes

Source: https://mathoverflow.net/questions/47619

Let `R` be a Noetherian normal excellent domain with fraction field `F`, let `S` be a finite
normal `R`-algebra with fraction field `L` such that `L / F` is a finite Galois extension, and
let `P` be a prime ideal of `S` lying over `p = P ∩ R`. Let `R̂_p` and `Ŝ_P` be the maximal-ideal
adic completions of the local rings `R_p` and `S_P` (which are integral domains by normality and
excellence), and let `F̂ = Frac(R̂_p)` and `L̂ = Frac(Ŝ_P)`.

The post asks two questions:
1. Does the standard proof for Dedekind domains carry over to show that `L̂ / F̂` is a finite
   Galois extension and the natural map `D(P/p) → Aut(L̂/F̂)` is an isomorphism?
2. Does every pair `P/p` of primes admit a pair of height-1 primes `V/v` with the same
   decomposition group `D(V/v) = D(P/p)`?

We formalize both questions and state the full resolution `Question1 ∧ ¬ Question2`:
* `Question1` is stated under the strictly weaker hypothesis that `R̂_p` and `Ŝ_Q` (for primes
  `Q` of `S` lying over `p`) are integral domains, which holds for every excellent normal domain.
* `Question2` is restricted to complete Noetherian local normal domains `R` (every complete
  Noetherian local ring is excellent by EGA IV₂, 7.8.3(iii)), so `¬ Question2` directly refutes
  the second question over Noetherian normal excellent domains.
-/

namespace OMA.S_mo_47619

/-- The decomposition group `D(P/p)` inside `Gal(L/F)`: the subgroup of `F`-automorphisms of `L`
preserving the image of `P` in `L`. -/
def decompGroup (R S F L : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Field F] [Field L] [Algebra F L] [Algebra S L] (P : Ideal S) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | ∀ x : L, x ∈ algebraMap S L '' (P : Set S) ↔ σ x ∈ algebraMap S L '' (P : Set S)}
  one_mem' _ := Iff.rfl
  mul_mem' hσ hτ x := (hτ x).trans (hσ _)
  inv_mem' {σ} hσ x :=
    ⟨fun hx => (hσ (σ⁻¹ x)).mpr (Eq.mp (congrArg (· ∈ algebraMap S L '' (P : Set S))
        (σ.apply_symm_apply x).symm) hx),
     fun hx => Eq.mp (congrArg (· ∈ algebraMap S L '' (P : Set S))
        (σ.apply_symm_apply x)) ((hσ (σ⁻¹ x)).mp hx)⟩

/-- The maximal-ideal adic completion of the localization `A_q` at a prime ideal `q`. -/
abbrev LocalCompletion (A : Type*) [CommRing A] (q : Ideal A) [q.IsPrime] : Type _ :=
  AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)

/-- Question 1 of MathOverflow 47619: `L̂ / F̂` is a finite Galois extension and the natural map
from the decomposition group `D(P/p)` to `Gal(L̂/F̂)` is a group isomorphism. -/
def Question1 : Prop :=
  ∀ (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p]
    [IsDomain (LocalCompletion R p)]
    (hQ : ∀ (Q : Ideal S) [Q.IsPrime] [Q.LiesOver p], IsDomain (LocalCompletion S Q)),
    letI : IsDomain (LocalCompletion S P) := hQ P
    let Rhat := LocalCompletion R p
    let Shat := LocalCompletion S P
    let Fhat := FractionRing Rhat
    let Lhat := FractionRing Shat
    ∃ (j : Rhat →+* Shat) (jF : Fhat →+* Lhat) (ιL : L →+* Lhat),
      (∀ x : Localization.AtPrime p,
        j (AdicCompletion.of _ _ x) =
          AdicCompletion.of _ _ (Localization.localRingHom p P (algebraMap R S) (P.over_def p) x)) ∧
      (∀ (n : ℕ) (x : Rhat),
        AdicCompletion.eval _ _ n x = 0 → AdicCompletion.eval _ _ n (j x) = 0) ∧
      (∀ r : Rhat, jF (algebraMap Rhat Fhat r) = algebraMap Shat Lhat (j r)) ∧
      (∀ s : S,
        ιL (algebraMap S L s) =
          algebraMap Shat Lhat (AdicCompletion.of _ _ (algebraMap S (Localization.AtPrime P) s))) ∧
      letI : Algebra Fhat Lhat := jF.toAlgebra
      FiniteDimensional Fhat Lhat ∧ IsGalois Fhat Lhat ∧
      ∃ Φ : decompGroup R S F L P ≃* (Lhat ≃ₐ[Fhat] Lhat),
        ∀ (σ : decompGroup R S F L P) (x : L), Φ σ (ιL x) = ιL (σ.1 x)

/-- Question 2 of MathOverflow 47619 (restricted to complete Noetherian local normal domains,
every one of which is excellent): does every pair `P/p` admit height-1 primes `V/v` with
`D(V/v) = D(P/p)`? -/
def Question2 : Prop :=
  ∀ (R S F L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [IsIntegrallyClosed S]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L] [IsGalois F L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p],
    1 < p.height → 1 < P.height →
    ∃ (v : Ideal R) (_ : v.IsPrime) (V : Ideal S) (_ : V.IsPrime) (_ : V.LiesOver v),
      v.height = 1 ∧ V.height = 1 ∧ decompGroup R S F L V = decompGroup R S F L P

/-- Full resolution of MathOverflow 47619: Question 1 holds affirmatively, while Question 2 is
false. -/
theorem main : Question1 ∧ ¬ Question2 := by
  sorry

end OMA.S_mo_47619
