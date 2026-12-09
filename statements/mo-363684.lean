import Mathlib

/-!
# A complex analytic interpretation of multiplicity on the special fiber of a flat family

Source: https://mathoverflow.net/questions/363684

Let `X` be an irreducible reduced affine complex variety `V(I) ⊆ ℂ^n × ℂ` whose projection
`π : X → 𝔸¹` (restricted over the unit disk `Δ = {z ∈ ℂ : |z| < 1}`) is flat, and let
`Z = V(P)` be an irreducible component of the special fiber `X_0 = π⁻¹(0)`. The algebraic
multiplicity of `Z` in `X_0` is the order of vanishing
`ord_Z(π*(t)) = length_{O_{X,Z}}(O_{X,Z} / (π*(t)))` of the base coordinate `t` along `Z`.
For a general point `p ∈ Z` (smooth in `Z` and not meeting any other component of `X_0`)
and any smooth embedded holomorphic disk `Δ_p ⊆ X` over `Δ` passing through `p` at `z = 0`,
meeting `X_0` only at `p`, and transversal to `Z` at `p`, the restriction `π|_{Δ_p} : Δ_p → Δ`
is locally identified with `z ↦ z^m` where `m = analyticOrderAt (π ∘ γ) 0`. The question asks
whether `m` coincides with the algebraic multiplicity of `Z` in general.
-/

namespace OMA.S_mo_363684

/-- Ambient polynomial ring `ℂ[x_0, ..., x_{n-1}, t]` with base coordinate `t = X (Fin.last n)`. -/
abbrev Poly (n : ℕ) := MvPolynomial (Fin (n + 1)) ℂ

/-- The base coordinate polynomial `t` on `ℂ^n × ℂ`. -/
noncomputable def tPoly (n : ℕ) : Poly n :=
  MvPolynomial.X (Fin.last n)

/-- The algebra homomorphism `ℂ[t] → ℂ[x_0, ..., x_{n-1}, t] / I` giving `π : X → 𝔸¹`. -/
noncomputable def baseRingHom {n : ℕ} (I : Ideal (Poly n)) :
    Polynomial ℂ →+* Poly n ⧸ I :=
  (Ideal.Quotient.mk I).comp (Polynomial.aeval (tPoly n)).toRingHom

/-- Flatness of the morphism `π : X → 𝔸¹` defined by `baseRingHom I : ℂ[t] → ℂ[x, t] / I`. -/
def IsFlatOverBase {n : ℕ} (I : Ideal (Poly n)) : Prop :=
  let _ : Algebra (Polynomial ℂ) (Poly n ⧸ I) := (baseRingHom I).toAlgebra
  Module.Flat (Polynomial ℂ) (Poly n ⧸ I)

/-- The pullback `π*(t)` of the local coordinate `t` in the coordinate ring of `X`. -/
noncomputable def tBar {n : ℕ} (I : Ideal (Poly n)) : Poly n ⧸ I :=
  Ideal.Quotient.mk I (tPoly n)

/-- Order of vanishing `length_{R_P}(R_P / (t))` of `t ∈ R` along a prime `P ⊂ R`. -/
noncomputable def orderOfVanishing {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] (t : R) : ℕ∞ :=
  Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ Ideal.span {algebraMap R (Localization.AtPrime P) t})

/-- The algebraic multiplicity of an irreducible component `Z = V(P)` of `X_0 = π⁻¹(0)`:
the order of vanishing `ord_Z(π*(t)) = length_{O_{X,Z}}(O_{X,Z} / (π*(t)))`. -/
noncomputable def fiberMultiplicity {n : ℕ} (I : Ideal (Poly n))
    (P : Ideal (Poly n ⧸ I)) [P.IsPrime] : ℕ∞ :=
  orderOfVanishing P (tBar I)

/-- The complex zero locus `V(J) ⊆ ℂ^{n+1}` of an ideal `J ⊆ ℂ[x_0, ..., x_{n-1}, t]`. -/
def zeroLocus {n : ℕ} (J : Ideal (Poly n)) : Set (Fin (n + 1) → ℂ) :=
  {p | ∀ g ∈ J, MvPolynomial.eval p g = 0}

/-- The differential `dg_p : ℂ^{n+1} → ℂ` of a polynomial `g` at a point `p ∈ ℂ^{n+1}`. -/
noncomputable def evalDiff {n : ℕ} (p : Fin (n + 1) → ℂ) (g : Poly n) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i : Fin (n + 1),
    (MvPolynomial.eval p (MvPolynomial.pderiv i g)) • LinearMap.proj i

/-- The Zariski tangent space `T_p V(Q) ⊆ ℂ^{n+1}` at `p`. -/
noncomputable def tangentSpace {n : ℕ} (Q : Ideal (Poly n)) (p : Fin (n + 1) → ℂ) :
    Submodule ℂ (Fin (n + 1) → ℂ) :=
  ⨅ g : Q, LinearMap.ker (evalDiff p g.1)

/-- Smooth point `p` of an irreducible affine variety `V(Q)`: `dim_ℂ T_p V(Q) = dim V(Q)`. -/
def IsSmoothPoint {n : ℕ} (Q : Ideal (Poly n)) (p : Fin (n + 1) → ℂ) : Prop :=
  p ∈ zeroLocus Q ∧
    (Module.finrank ℂ (tangentSpace Q p) : WithBot ℕ∞) = ringKrullDim (Poly n ⧸ Q)

/-- A smooth embedded holomorphic disk `Δ_p ⊆ X` over the unit disk `Δ = {|z| < 1}` passing
through `p ∈ Z` at `z = 0`, meeting `X_0` only at `p`, and transversal to `Z` at `p`. -/
def IsTransversalDisk {n : ℕ} (I Q : Ideal (Poly n)) (p : Fin (n + 1) → ℂ)
    (γ : ℂ → (Fin (n + 1) → ℂ)) : Prop :=
  DifferentiableOn ℂ γ (Metric.ball 0 1) ∧
  (∀ z ∈ Metric.ball 0 1, ‖γ z (Fin.last n)‖ < 1) ∧
  (∀ z ∈ Metric.ball 0 1, γ z ∈ zeroLocus I) ∧
  γ 0 = p ∧
  Set.InjOn γ (Metric.ball 0 1) ∧
  (∀ z ∈ Metric.ball 0 1, deriv γ z ≠ 0) ∧
  (∀ z ∈ Metric.ball 0 1, γ z (Fin.last n) = 0 → z = 0) ∧
  deriv γ 0 ∉ tangentSpace Q p

/-- Does the analytic branching degree `m = analyticOrderAt (π ∘ γ) 0` of a holomorphic disk
transversal to `Z` at a general point `p ∈ Z` always coincide with the algebraic multiplicity
`fiberMultiplicity I P` of `Z` in the special fiber `X_0`? -/
theorem main :
    ∀ (n : ℕ) (I : Ideal (Poly n)) [I.IsPrime],
      IsFlatOverBase I →
      ∀ (P : Ideal (Poly n ⧸ I)) [P.IsPrime],
        P ∈ (Ideal.span {tBar I}).minimalPrimes →
        ∃ (h : Poly n),
          h ∉ P.comap (Ideal.Quotient.mk I) ∧
          ∀ (p : Fin (n + 1) → ℂ),
            IsSmoothPoint (P.comap (Ideal.Quotient.mk I)) p →
            MvPolynomial.eval p h ≠ 0 →
            (∀ P' ∈ (Ideal.span {tBar I}).minimalPrimes,
              P' ≠ P → p ∉ zeroLocus (P'.comap (Ideal.Quotient.mk I))) →
            ∀ (γ : ℂ → (Fin (n + 1) → ℂ)),
              IsTransversalDisk I (P.comap (Ideal.Quotient.mk I)) p γ →
              analyticOrderAt (fun z => γ z (Fin.last n)) 0 = fiberMultiplicity I P := by
  sorry

end OMA.S_mo_363684
