import OMAStatements.S_mo_404462
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.NormNum

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

namespace OMA.R_mo_404462_R1

open OMA.S_mo_404462 NumberField NumberField.InfinitePlace Real
open scoped NumberField

/-- The signature, discriminant and complete decompositions of 2 and 3 of the root field. -/
def H1 : Prop :=
  ∃ h : Irreducible definingPolynomial,
    letI : Fact (Irreducible definingPolynomial) := ⟨h⟩
    let K := AdjoinRoot definingPolynomial
    (nrRealPlaces K = 0 ∧ nrComplexPlaces K = 12) ∧
      |discr K| = (163 : ℤ)^16 ∧
      (∀ p ∈ ({2, 3} : Finset ℕ), ∃ P : Fin 8 ↪ IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        (∀ i, Ideal.absNorm (P i).asIdeal = p ^ 3) ∧
        (∏ i, (P i).asIdeal) = Ideal.span {(p : 𝓞 K)})

/-- The numerical fifth-order certificate, with the three prime powers at each of 2 and 3. -/
def H2 : Prop :=
  let weight : ℝ := (2/3) + (14949/10000)*(2/3)^2 + (4821/2500)*(2/3)^3 +
    (407/250)*(2/3)^4 + (6393/5000)*(2/3)^5
  let eulerPoly (x : ℝ) : ℝ := 1 + (14949/10000)*x + (4821/5000)*x^2 + (407/1500)*x^3 + (6393/120000)*x^4
  let primePart (p : ℕ) (x : ℝ) : ℝ := 8 * (3*x) * (eulerPoly (3*x)/(p:ℝ)^6 + eulerPoly (6*x)/(p:ℝ)^12 +
      eulerPoly (9*x)/(p:ℝ)^18)
  let zetaInteger (r : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^r
  let arch : ℝ := (3/2 + 8*log 163 + 12*(1-eulerMascheroniConstant-log 2-log π)) +
    (14949/10000)*(5/4-12*(π^2/6-1)) +
    (4821/2500)*(9/8-12*(zetaInteger 3-1)) +
    (407/250)*(17/16-12*(π^4/90-1)) +
    (6393/5000)*(33/32-12*(zetaInteger 5-1))
  ∀ m : ℕ, (m : ℝ)*weight ≤ arch - primePart 2 (log 2) - primePart 3 (log 3) → m < 4

/-- Analytic inputs for the same ideal series: finite even order and a weighted explicit
formula bound, together with a signed completed factor and the right-half-plane square. -/
def H3 : Prop :=
  ∀ h : Irreducible definingPolynomial,
    letI : Fact (Irreducible definingPolynomial) := ⟨h⟩
    let K := AdjoinRoot definingPolynomial
    ((nrRealPlaces K = 0 ∧ nrComplexPlaces K = 12) ∧
      |discr K| = (163 : ℤ)^16 ∧
      (∀ p ∈ ({2, 3} : Finset ℕ), ∃ P : Fin 8 ↪ IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        (∀ i, Ideal.absNorm (P i).asIdeal = p ^ 3) ∧
        (∏ i, (P i).asIdeal) = Ideal.span {(p : 𝓞 K)})) →
    ∃ Z : ℂ → ℂ, IsDedekindZetaContinuation K Z ∧
      (let weight : ℝ := (2/3) + (14949/10000)*(2/3)^2 + (4821/2500)*(2/3)^3 +
        (407/250)*(2/3)^4 + (6393/5000)*(2/3)^5
      let eulerPoly (x : ℝ) : ℝ := 1 + (14949/10000)*x + (4821/5000)*x^2 + (407/1500)*x^3 + (6393/120000)*x^4
      let primePart (p : ℕ) (x : ℝ) : ℝ := 8 * (3*x) * (eulerPoly (3*x)/(p:ℝ)^6 + eulerPoly (6*x)/(p:ℝ)^12 +
          eulerPoly (9*x)/(p:ℝ)^18)
      let zetaInteger (r : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^r
      let arch : ℝ := (3/2 + 8*log 163 + 12*(1-eulerMascheroniConstant-log 2-log π)) +
        (14949/10000)*(5/4-12*(π^2/6-1)) +
        (4821/2500)*(9/8-12*(zetaInteger 3-1)) +
        (407/250)*(17/16-12*(π^4/90-1)) +
        (6393/5000)*(33/32-12*(zetaInteger 5-1))
      ∃ m : ℕ, analyticOrderAt Z (1 / 2) = (m : ℕ∞) ∧ Even m ∧ (m : ℝ)*weight ≤ arch - primePart 2 (log 2) - primePart 3 (log 3)) ∧
      (∃ (T Λ : ℂ → ℂ) (N : ℝ), AnalyticOnNhd ℂ T ({1}ᶜ : Set ℂ) ∧ Differentiable ℂ Λ ∧
        (∀ s : ℂ, Λ s = -((N : ℂ) ^ (1 / 2 - s) * Λ (1 - s))) ∧
        (∀ s : ℂ, 1 < s.re → Z s = (Λ s * (Complex.Gammaℝ (s + 1))⁻¹ ^ 6) ^ 2 * T s))

/-- Transfer the square from the half-plane to the punctured plane and evaluate the signed
functional equation at its fixed point. -/
def H4 : Prop :=
  ∀ (Z T Λ : ℂ → ℂ) (N : ℝ), AnalyticOnNhd ℂ Z ({1}ᶜ : Set ℂ) →
    AnalyticOnNhd ℂ T ({1}ᶜ : Set ℂ) → Differentiable ℂ Λ →
    (∀ s : ℂ, Λ s = -((N : ℂ) ^ (1 / 2 - s) * Λ (1 - s))) →
    (∀ s : ℂ, 1 < s.re → Z s = (Λ s * (Complex.Gammaℝ (s + 1))⁻¹ ^ 6) ^ 2 * T s) →
    Set.EqOn Z (fun s => (Λ s * (Complex.Gammaℝ (s + 1))⁻¹ ^ 6) ^ 2 * T s) ({1}ᶜ : Set ℂ) ∧ Z (1 / 2) = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_404462.main := by
  intro ha hnum hanalytic htransfer
  obtain ⟨h, hdata⟩ := ha
  let _ : Fact (Irreducible definingPolynomial) := ⟨h⟩
  obtain ⟨Z, hZ, ⟨m, hm, heven, hbound⟩, T, Λ, N, hT, hΛ, hfe, hr⟩ := hanalytic h hdata
  have hz := (htransfer Z T Λ N hZ.1 hT hΛ hfe hr).2
  have han := hZ.1 (1 / 2 : ℂ) (by norm_num)
  have hlt := hnum m hbound
  have hpos : m ≠ 0 := by
    intro he
    exact han.analyticOrderAt_ne_zero.mpr hz (hm.trans (by rw [he]; rfl))
  obtain ⟨k, hk⟩ := heven
  have htwo : m = 2 := by omega
  have horder : analyticOrderAt Z (1 / 2) = ((2 : ℕ) : ℕ∞) := hm.trans (by rw [htwo])
  obtain ⟨hlo, hhi⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han).mp horder
  exact ⟨h, Z, hZ, hz, by simpa using hlo 1 (by decide), hhi⟩

end OMA.R_mo_404462_R1
