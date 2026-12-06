import Mathlib.Analysis.Complex.CauchyIntegral

namespace OMA.S_mo_495980

/-- Addition in the ring of Eisenstein integers `ℤ[ω]` (`ω = (-1 + i √3) / 2`), represented in
coordinates `(a, b) ↦ a + b ω` as the ring of integers of `K = ℚ(√(-3))`. -/
def eisensteinAdd (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 + y.1, x.2 + y.2)

/-- Subtraction in the ring of Eisenstein integers `ℤ[ω]`. -/
def eisensteinSub (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - y.1, x.2 - y.2)

/-- Multiplication in `ℤ[ω]`, using the minimal polynomial `ω^2 + ω + 1 = 0`. -/
def eisensteinMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Norm `N_{K/ℚ}(a + b ω) = a^2 - a b + b^2` on `ℤ[ω]`. -/
def eisensteinNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- An element `u ∈ ℤ[ω]` is a unit (`N(u) = 1`). -/
def IsEisensteinUnit (u : ℤ × ℤ) : Prop :=
  eisensteinNorm u = 1

/-- Divisibility `x ∣ y` in `ℤ[ω]`. -/
def EisensteinDvd (x y : ℤ × ℤ) : Prop :=
  ∃ z : ℤ × ℤ, y = eisensteinMul x z

/-- Coprimality in `ℤ[ω]`: every common divisor is a unit. -/
def EisensteinCoprime (x y : ℤ × ℤ) : Prop :=
  ∀ d : ℤ × ℤ, EisensteinDvd d x → EisensteinDvd d y → IsEisensteinUnit d

/-- Prime elements of `ℤ[ω]` (generators of nonzero prime ideals of `O_K`). -/
def IsEisensteinPrime (pi : ℤ × ℤ) : Prop :=
  pi ≠ (0, 0) ∧ ¬ IsEisensteinUnit pi ∧
    ∀ x y : ℤ × ℤ, EisensteinDvd pi (eisensteinMul x y) →
      EisensteinDvd pi x ∨ EisensteinDvd pi y

/-- The primitive cube root of unity `ω = (-1 + i √3) / 2 ∈ ℂ`. -/
noncomputable def omegaComplex : ℂ :=
  ((-1 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Canonical embedding `ℤ[ω] → ℂ` given by `(a, b) ↦ a + b ω`. -/
noncomputable def eisensteinToComplex (x : ℤ × ℤ) : ℂ :=
  (x.1 : ℂ) + (x.2 : ℂ) * omegaComplex

/-- A rational prime `p` splits in `K = ℚ(√(-3))` with prime factor `ϖ ∈ ℤ[ω]`: `p` is an
unramified prime (`p ≠ 3`) and `N_{K/ℚ}(ϖ) = p`. -/
def IsSplitPrimeFactor (p : ℕ) (varpi : ℤ × ℤ) : Prop :=
  Nat.Prime p ∧ p ≠ 3 ∧ eisensteinNorm varpi = (p : ℤ)

/-- The residue quotient `ℤ[ω] / (π)` modulo an Eisenstein integer `π`. -/
def EisensteinRes (pi : ℤ × ℤ) : Type :=
  Quot fun x y : ℤ × ℤ => EisensteinDvd pi (eisensteinSub x y)

/-- Affine points over `ℤ[ω] / (π)` of the CM elliptic curve `E : y^2 = x^3 + ϖ^2 / 4`, written
as `4 y^2 ≡ 4 x^3 + ϖ^2 (mod π)` at every prime `π ∤ 6 ϖ`. -/
def IsCMCurveAffinePoint (varpi pi : ℤ × ℤ) (P : EisensteinRes pi × EisensteinRes pi) : Prop :=
  ∃ x y : ℤ × ℤ,
    P.1 = Quot.mk _ x ∧ P.2 = Quot.mk _ y ∧
    EisensteinDvd pi
      (eisensteinSub
        (eisensteinMul (4, 0) (eisensteinMul y y))
        (eisensteinAdd
          (eisensteinMul (4, 0) (eisensteinMul x (eisensteinMul x x)))
          (eisensteinMul varpi varpi)))

/-- Number of affine `(ℤ[ω] / (π))`-rational points of `E : y^2 = x^3 + ϖ^2 / 4`. -/
noncomputable def cmCurveAffineCount (varpi pi : ℤ × ℤ) : ℕ :=
  Nat.card { P : EisensteinRes pi × EisensteinRes pi // IsCMCurveAffinePoint varpi pi P }

/-- Algebraic Hecke character `ψ` (presented on generators of ideals of the principal ideal domain
`ℤ[ω]`) of exact conductor `(fcond)` associated to the CM elliptic curve `E : y^2 = x^3 + ϖ^2 / 4`
over `K = ℚ(√(-3))`: multiplicative, trivial on `ℤ[ω]^×`, zero when non-coprime to `fcond`, of
infinity type `(1, 0)` on `x ≡ 1 (mod fcond)`, with `(fcond)` the minimal such modulus, and
matching `#E(O_K / (π)) = N(π) + 1 - (ψ(π) + conj(ψ(π)))` at every good prime `π ∤ 6 ϖ`. -/
def IsCMCurveHeckeCharacter (varpi fcond : ℤ × ℤ) (psi : ℤ × ℤ → ℂ) : Prop :=
  fcond ≠ (0, 0) ∧
    psi (1, 0) = 1 ∧
    (∀ x y : ℤ × ℤ, psi (eisensteinMul x y) = psi x * psi y) ∧
    (∀ u : ℤ × ℤ, IsEisensteinUnit u → psi u = 1) ∧
    (∀ x : ℤ × ℤ, ¬ EisensteinCoprime x fcond → psi x = 0) ∧
    (∀ x : ℤ × ℤ, EisensteinDvd fcond (eisensteinSub x (1, 0)) →
      psi x = eisensteinToComplex x) ∧
    (∀ f' : ℤ × ℤ, EisensteinDvd f' fcond → ¬ EisensteinDvd fcond f' →
      ¬ ∀ x : ℤ × ℤ, EisensteinCoprime x fcond →
        EisensteinDvd f' (eisensteinSub x (1, 0)) → psi x = eisensteinToComplex x) ∧
    ∀ pi : ℤ × ℤ, IsEisensteinPrime pi →
      ¬ EisensteinDvd pi (eisensteinMul (6, 0) varpi) →
      ((cmCurveAffineCount varpi pi : ℤ) : ℂ) =
        (eisensteinNorm pi : ℂ) - (psi pi + starRingEnd ℂ (psi pi))

/-- Fourier coefficients `a_n = ∑_{N(𝔞) = n} ψ(𝔞) = (1 / 6) ∑_{x ∈ ℤ[ω], N(x) = n} ψ(x)` of the
Hecke theta series attached to `ψ` (every `x ∈ ℤ[ω]` of norm `n ≥ 1` satisfies `|x.1|, |x.2| ≤ n`
since `3 x.1^2, 3 x.2^2 ≤ 4 N(x)`). -/
def IsHeckeThetaCoeffs (psi : ℤ × ℤ → ℂ) (a : ℕ → ℂ) : Prop :=
  a 0 = 0 ∧
    ∀ n : ℕ, 1 ≤ n →
      (6 : ℂ) * a n =
        ∑ x ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
            (fun x => eisensteinNorm x = (n : ℤ)),
          psi x

/-- The complex upper half-plane `H = {τ ∈ ℂ : Im(τ) > 0}`. -/
def UpperHalfPlaneSet : Set ℂ :=
  {tau : ℂ | 0 < tau.im}

/-- Membership in `SL_2(ℤ)`. -/
def IsSL2Z (gamma : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  gamma 0 0 * gamma 1 1 - gamma 0 1 * gamma 1 0 = 1

/-- Membership in the Hecke congruence subgroup `Γ_0(N)`. -/
def InGamma0 (N : ℕ) (gamma : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsSL2Z gamma ∧ (N : ℤ) ∣ gamma 1 0

/-- Membership in the congruence subgroup `Γ_1(N)`. -/
def InGamma1 (N : ℕ) (gamma : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  InGamma0 N gamma ∧ (N : ℤ) ∣ (gamma 0 0 - 1) ∧ (N : ℤ) ∣ (gamma 1 1 - 1)

/-- Fractional linear action `γ τ = (a τ + b) / (c τ + d)` of `γ ∈ SL_2(ℤ)` on `ℂ`. -/
noncomputable def moebiusAct (gamma : Matrix (Fin 2) (Fin 2) ℤ) (tau : ℂ) : ℂ :=
  ((gamma 0 0 : ℂ) * tau + (gamma 0 1 : ℂ)) / ((gamma 1 0 : ℂ) * tau + (gamma 1 1 : ℂ))

/-- Weight-`2` slash operator `(f |_2 γ)(τ) = (c τ + d)^(-2) f(γ τ)`. -/
noncomputable def slashTwo (f : ℂ → ℂ) (gamma : Matrix (Fin 2) (Fin 2) ℤ) (tau : ℂ) : ℂ :=
  ((gamma 1 0 : ℂ) * tau + (gamma 1 1 : ℂ)) ^ (-2 : ℤ) * f (moebiusAct gamma tau)

/-- A Dirichlet character `χ : ℤ → ℂ` modulo `N ≥ 1`. -/
def IsDirichletCharMod (N : ℕ) (chi : ℤ → ℂ) : Prop :=
  1 ≤ N ∧
    chi 1 = 1 ∧
    (∀ a b : ℤ, chi (a * b) = chi a * chi b) ∧
    (∀ a : ℤ, chi (a + (N : ℤ)) = chi a) ∧
    ∀ a : ℤ, ¬ Int.gcd a (N : ℤ) = 1 → chi a = 0

/-- A Dirichlet character `χ` modulo `N` has exact multiplicative order `3` (cubic Nebentypus). -/
def IsCubicDirichletChar (N : ℕ) (chi : ℤ → ℂ) : Prop :=
  IsDirichletCharMod N chi ∧
    (∀ a : ℤ, Int.gcd a (N : ℤ) = 1 → chi a ^ 3 = 1) ∧
    ∃ a : ℤ, Int.gcd a (N : ℤ) = 1 ∧ chi a ≠ 1

/-- Holomorphic weight-`2` cusp form `f ∈ S_2(Γ_0(N), χ)` (hence in `S_2(Γ_1(N))`): holomorphic on
`H`, weight-`2` modular on `Γ_0(N)` with Nebentypus `χ`, and exponentially decaying at all cusps. -/
def IsWeightTwoCuspForm (N : ℕ) (chi : ℤ → ℂ) (f : ℂ → ℂ) : Prop :=
  IsDirichletCharMod N chi ∧
    DifferentiableOn ℂ f UpperHalfPlaneSet ∧
    (∀ gamma : Matrix (Fin 2) (Fin 2) ℤ, InGamma0 N gamma →
      ∀ tau ∈ UpperHalfPlaneSet, slashTwo f gamma tau = chi (gamma 1 1) * f tau) ∧
    ∀ gamma : Matrix (Fin 2) (Fin 2) ℤ, IsSL2Z gamma →
      ∃ C c y0 : ℝ, 0 < C ∧ 0 < c ∧ 0 < y0 ∧
        ∀ tau ∈ UpperHalfPlaneSet, y0 ≤ tau.im →
          ‖slashTwo f gamma tau‖ ≤ C * Real.exp (-c * tau.im)

/-- Convergent Fourier expansion `f(τ) = ∑_{n ≥ 0} a_n exp(2 π i n τ)` on `H`. -/
def HasFourierExpansion (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ tau ∈ UpperHalfPlaneSet,
    HasSum (fun n : ℕ => a n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * tau))
      (f tau)

/-- Normalized weight-`2` Hecke eigenform `f = ∑_{n ≥ 1} a_n q^n ∈ S_2(Γ_0(N), χ)`. -/
def IsNormalizedHeckeEigenform (N : ℕ) (chi : ℤ → ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  IsWeightTwoCuspForm N chi f ∧
    HasFourierExpansion f a ∧
    a 0 = 0 ∧
    a 1 = 1 ∧
    (∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) ∧
    ∀ q k : ℕ, Nat.Prime q →
      a (q ^ (k + 2)) = a q * a (q ^ (k + 1)) - chi (q : ℤ) * (q : ℂ) * a (q ^ k)

/-- Weight-`2` newform of exact level `N` and Nebentypus `χ` (Atkin--Lehner--Li): a normalized
Hecke eigenform in `S_2(Γ_0(N), χ)` whose prime-to-`N` Hecke eigenvalues do not arise from any
normalized Hecke eigenform of a proper divisor level `M ∣ N`, `M < N`. -/
def IsWeightTwoNewform (N : ℕ) (chi : ℤ → ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  IsNormalizedHeckeEigenform N chi f a ∧
    ∀ M : ℕ, M ∣ N → M < N →
      ∀ (chi' : ℤ → ℂ) (g : ℂ → ℂ) (b : ℕ → ℂ),
        IsNormalizedHeckeEigenform M chi' g b →
        ¬ ∀ n : ℕ, Nat.Coprime n N → b n = a n

/-- The rational cusp `γ 0 = b / d ∈ ℚ` for `γ ∈ Γ_1(N)` (`N ≥ 2` forces `d ≡ 1 (mod N)`, so
`d ≠ 0`). -/
def cuspRational (gamma : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (gamma 0 1 : ℚ) / (gamma 1 1 : ℚ)

/-- The oldform cusp period integral `∫_0^r f(p^k τ) dτ = (∫_0^{i∞} - ∫_r^{r + i∞}) f(p^k τ) dτ`,
parametrized along the two vertical upper-half-plane geodesics `τ = i y` and `τ = r + i y`
(`y ∈ (0, ∞)`), which converges absolutely by exponential cusp decay at `0`, `r`, and `i∞`. -/
noncomputable def oldformCuspPeriod (f : ℂ → ℂ) (p : ℕ) (k : ℤ) (r : ℚ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ),
    Complex.I *
      (f ((((p : ℝ) ^ k * y : ℝ) : ℂ) * Complex.I) -
        f ((((p : ℝ) ^ k : ℝ) : ℂ) * ((r : ℂ) + (y : ℂ) * Complex.I)))

/-- MathOverflow 495980 (yhb, 2025): for `K = ℚ(√(-3))`, a rational prime `p` splitting in `K`
with factor `ϖ`, the Hecke character `ψ` associated to the CM elliptic curve
`E : y^2 = x^3 + ϖ^2 / 4`, and the weight-`2` Hecke theta newform `f` on `Γ_1(N)` with cubic
Nebentypus on `Γ_0(N)`, for every `γ ∈ Γ_1(N)` there exists `k ∈ ℤ` such that
`∫_0^{γ 0} f(p^k τ) dτ = 0`. -/
theorem main :
    ∀ (p N : ℕ) (varpi fcond : ℤ × ℤ) (psi : ℤ × ℤ → ℂ)
      (chi : ℤ → ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ),
      2 ≤ N →
      IsSplitPrimeFactor p varpi →
      IsCMCurveHeckeCharacter varpi fcond psi →
      IsHeckeThetaCoeffs psi a →
      IsCubicDirichletChar N chi →
      IsWeightTwoNewform N chi f a →
      ∀ gamma : Matrix (Fin 2) (Fin 2) ℤ,
        InGamma1 N gamma →
        ∃ k : ℤ, oldformCuspPeriod f p k (cuspRational gamma) = 0 := by
  sorry

end OMA.S_mo_495980
