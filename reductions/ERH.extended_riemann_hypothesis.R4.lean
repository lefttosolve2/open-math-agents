import FormalConjectures.Millennium.RiemannHypothesis

-- Reduction ERH.extended_riemann_hypothesis.R4 of the Extended Riemann Hypothesis
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Schwarz Reflection & Universe-Monomorphic Upper-Half-Strip Reduction of ERH

Reduces `ERH.extended_riemann_hypothesis` (universe-polymorphic over `K : Type u`, full critical
strip `0 < Re s < 1`) to:
1. `H1`: **Schwarz Reflection for Dedekind Zeta Continuations** — for any number field `K : Type`
   and any analytic continuation `Z` satisfying `ERH.IsDedekindZeta K Z`, the conjugate reflection
   `s ↦ conj (Z (conj s))` also satisfies `ERH.IsDedekindZeta K`.
2. `H2`: **Upper Half-Strip ERH (`K : Type`, `0 ≤ Im s`)** — every zero of a Dedekind zeta
   continuation of `K : Type` with `0 < Re s < 1` and `0 ≤ Im s` lies on `Re s = 1/2`.

`main` lowers any `K : Type u` into `ℂ` via `IsAlgClosed.lift` (preserving `NumberField.dedekindZeta`),
and reflects zeros with `Im s < 0` into `0 ≤ Im (conj s)` using `H1`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R4

open Complex NumberField
open scoped NumberField

/-- Schwarz reflection invariance of `ERH.IsDedekindZeta` on `ℂ \ {1}`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ),
    ERH.IsDedekindZeta K Z →
    ERH.IsDedekindZeta K (fun s => starRingEnd ℂ (Z (starRingEnd ℂ s)))

/-- Upper half-strip ERH for number fields in `Type 0`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ),
    ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → 0 ≤ s.im → Z s = 0 → s.re = 1 / 2

theorem dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] (e : K ≃+* L) : dedekindZeta K = dedekindZeta L := by
  let r : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let i : Ideal (𝓞 K) ≃ Ideal (𝓞 L) := (Ideal.relIsoOfBijective r.toRingHom r.bijective).symm.toEquiv
  have hnorm (I : Ideal (𝓞 K)) : Ideal.absNorm I = Ideal.absNorm (i I) :=
    Nat.card_congr (Ideal.quotientEquiv I (i I) r rfl).toEquiv
  have hcard (n : ℕ) : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      Nat.card {J : Ideal (𝓞 L) // Ideal.absNorm J = n} :=
    Nat.card_congr (i.subtypeEquiv fun I => by rw [hnorm I])
  funext z
  simp only [dedekindZeta, hcard]

theorem main : H1 → H2 → type_of% @ERH.extended_riemann_hypothesis := by
  intro hrefl hupper K _ _ Z hZ s hpos hlt hz
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ)
  let L := f.fieldRange
  let e : K ≃+* L := f.equivFieldRange.toRingEquiv
  let _ : NumberField L := NumberField.of_ringEquiv K L e
  have hL : ERH.IsDedekindZeta L Z :=
    ⟨hZ.1, fun z h => (hZ.2 z h).trans (congrFun (dedekindZeta_eq_of_ringEquiv e) z)⟩
  by_cases him : 0 ≤ s.im
  · exact hupper L Z hL s hpos hlt him hz
  · have hL' : ERH.IsDedekindZeta L (fun z => starRingEnd ℂ (Z (starRingEnd ℂ z))) :=
      hrefl L Z hL
    have hre_conj : (starRingEnd ℂ s).re = s.re := Complex.conj_re s
    have him_conj : 0 ≤ (starRingEnd ℂ s).im := by
      rw [Complex.conj_im]; linarith
    have hz_conj : starRingEnd ℂ (Z (starRingEnd ℂ (starRingEnd ℂ s))) = 0 := by
      rw [Complex.conj_conj, hz, map_zero]
    have := hupper L (fun z => starRingEnd ℂ (Z (starRingEnd ℂ z))) hL'
      (starRingEnd ℂ s) (hre_conj ▸ hpos) (hre_conj ▸ hlt) him_conj hz_conj
    rwa [hre_conj] at this

end OMA.R_ERH_extended_riemann_hypothesis_R4
