import OMAStatements.S_mo_495980
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-! Disproof of MathOverflow 495980 (zero periods of old modular forms). -/

namespace Mathoverflow495980

/-- Addition in the ring of Eisenstein integers `Z[omega]` (`omega = (-1 + i * sqrt(3)) / 2`),
represented in coordinates `(a, b) |-> a + b * omega` as the ring of integers of `Q(sqrt(-3))`. -/
def eisensteinAdd (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 + y.1, x.2 + y.2)

/-- Subtraction in the ring of Eisenstein integers `Z[omega]`. -/
def eisensteinSub (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - y.1, x.2 - y.2)

/-- Multiplication in `Z[omega]`, using `omega^2 + omega + 1 = 0`. -/
def eisensteinMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Galois conjugation `conj(a + b * omega) = (a - b) - b * omega` on `Z[omega]`. -/
def eisensteinConj (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - x.2, -x.2)

/-- Field norm `N_{K/Q}(a + b * omega) = a^2 - a * b + b^2` on `Z[omega]`. -/
def eisensteinNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Unit predicate `N(u) = 1` on `Z[omega]`. -/
def IsEisensteinUnit (u : ℤ × ℤ) : Prop :=
  eisensteinNorm u = 1

/-- Divisibility in `Z[omega]`. -/
def EisensteinDvd (x y : ℤ × ℤ) : Prop :=
  ∃ z : ℤ × ℤ, y = eisensteinMul x z

/-- Coprimality in `Z[omega]`: every common divisor is a unit. -/
def EisensteinCoprime (x y : ℤ × ℤ) : Prop :=
  ∀ d : ℤ × ℤ, EisensteinDvd d x → EisensteinDvd d y → IsEisensteinUnit d

/-- Prime elements of `Z[omega]` (generators of nonzero prime ideals of `O_K`). -/
def IsEisensteinPrime (pi : ℤ × ℤ) : Prop :=
  pi ≠ (0, 0) ∧ ¬ IsEisensteinUnit pi ∧
    ∀ x y : ℤ × ℤ, EisensteinDvd pi (eisensteinMul x y) →
      EisensteinDvd pi x ∨ EisensteinDvd pi y

/-- The primitive cube root of unity `omega = (-1 + i * sqrt(3)) / 2` in `C`. -/
noncomputable def omegaComplex : ℂ :=
  ((-1 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Canonical embedding `Z[omega] -> C` sending `(a, b)` to `a + b * omega`. -/
noncomputable def eisensteinToComplex (x : ℤ × ℤ) : ℂ :=
  (x.1 : ℂ) + (x.2 : ℂ) * omegaComplex

/-- A rational prime `p` splits in `K = Q(sqrt(-3))` with prime factor `varpi` in `Z[omega]`: `p`
is unramified (`p != 3`) and `N_{K/Q}(varpi) = p`. -/
def IsSplitPrimeFactor (p : ℕ) (varpi : ℤ × ℤ) : Prop :=
  Nat.Prime p ∧ p ≠ 3 ∧ eisensteinNorm varpi = (p : ℤ)

/-- Residue quotient `Z[omega] / (pi)` modulo an Eisenstein integer `pi`. -/
def EisensteinRes (pi : ℤ × ℤ) : Type :=
  Quot fun x y : ℤ × ℤ => EisensteinDvd pi (eisensteinSub x y)

/-- Affine points over `Z[omega] / (pi)` of the CM elliptic curve `E : y^2 = x^3 + varpi^2 / 4`,
written as `4 * y^2 = 4 * x^3 + varpi^2 (mod pi)` for `pi` not dividing `6 * varpi`. -/
def IsCMCurveAffinePoint (varpi pi : ℤ × ℤ) (P : EisensteinRes pi × EisensteinRes pi) : Prop :=
  ∃ x y : ℤ × ℤ,
    P.1 = Quot.mk _ x ∧ P.2 = Quot.mk _ y ∧
    EisensteinDvd pi
      (eisensteinSub
        (eisensteinMul (4, 0) (eisensteinMul y y))
        (eisensteinAdd
          (eisensteinMul (4, 0) (eisensteinMul x (eisensteinMul x x)))
          (eisensteinMul varpi varpi)))

/-- Number of affine `(Z[omega] / (pi))`-rational points of `E : y^2 = x^3 + varpi^2 / 4`. -/
noncomputable def cmCurveAffineCount (varpi pi : ℤ × ℤ) : ℕ :=
  Nat.card { P : EisensteinRes pi × EisensteinRes pi // IsCMCurveAffinePoint varpi pi P }

/-- Affine points over `Z[omega] / (pi)` of the isomorphic global integral Weierstrass model
`y^2 + varpi * y = x^3` (obtained via `y |-> y + varpi / 2`, smooth at all `pi` not dividing
`3 * varpi`, including the inert prime `(2)`). -/
def IsCMCurveMinimalAffinePoint (varpi pi : ℤ × ℤ)
    (P : EisensteinRes pi × EisensteinRes pi) : Prop :=
  ∃ x y : ℤ × ℤ,
    P.1 = Quot.mk _ x ∧ P.2 = Quot.mk _ y ∧
    EisensteinDvd pi
      (eisensteinSub
        (eisensteinAdd (eisensteinMul y y) (eisensteinMul varpi y))
        (eisensteinMul x (eisensteinMul x x)))

/-- Number of affine `(Z[omega] / (pi))`-rational points of `y^2 + varpi * y = x^3`. -/
noncomputable def cmCurveMinimalAffineCount (varpi pi : ℤ × ℤ) : ℕ :=
  Nat.card { P : EisensteinRes pi × EisensteinRes pi // IsCMCurveMinimalAffinePoint varpi pi P }

/-- Algebraic Hecke character `psi` of exact conductor `(fcond)` associated to the CM elliptic
curve `E : y^2 = x^3 + varpi^2 / 4` over `K = Q(sqrt(-3))`. -/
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

/-- Fourier coefficients `a_n = (1 / 6) * sum_{N(x) = n} psi(x)` of the Hecke theta series of
`psi`. -/
def IsHeckeThetaCoeffs (psi : ℤ × ℤ → ℂ) (a : ℕ → ℂ) : Prop :=
  a 0 = 0 ∧
    ∀ n : ℕ, 1 ≤ n →
      (6 : ℂ) * a n =
        ∑ x ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
            (fun x => eisensteinNorm x = (n : ℤ)),
          psi x

/-- The complex upper half-plane `H = {tau in C : Im(tau) > 0}`. -/
def UpperHalfPlaneSet : Set ℂ :=
  {tau : ℂ | 0 < tau.im}

/-- Explicit `2 x 2` integer matrix `[[a, b], [c, d]]`. -/
def mat2 (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Membership in `SL_2(Z)`. -/
def IsSL2Z (gamma : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  gamma 0 0 * gamma 1 1 - gamma 0 1 * gamma 1 0 = 1

/-- Membership in the Hecke congruence subgroup `Gamma_0(N)`. -/
def InGamma0 (N : ℕ) (gamma : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsSL2Z gamma ∧ (N : ℤ) ∣ gamma 1 0

/-- Membership in the congruence subgroup `Gamma_1(N)`. -/
def InGamma1 (N : ℕ) (gamma : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  InGamma0 N gamma ∧ (N : ℤ) ∣ (gamma 0 0 - 1) ∧ (N : ℤ) ∣ (gamma 1 1 - 1)

/-- Fractional linear action `gamma * tau = (a * tau + b) / (c * tau + d)` on `C`. -/
noncomputable def moebiusAct (gamma : Matrix (Fin 2) (Fin 2) ℤ) (tau : ℂ) : ℂ :=
  ((gamma 0 0 : ℂ) * tau + (gamma 0 1 : ℂ)) / ((gamma 1 0 : ℂ) * tau + (gamma 1 1 : ℂ))

/-- Weight-`2` slash operator `(f |_2 gamma)(tau) = (c * tau + d)^(-2) * f(gamma * tau)`. -/
noncomputable def slashTwo (f : ℂ → ℂ) (gamma : Matrix (Fin 2) (Fin 2) ℤ) (tau : ℂ) : ℂ :=
  ((gamma 1 0 : ℂ) * tau + (gamma 1 1 : ℂ)) ^ (-2 : ℤ) * f (moebiusAct gamma tau)

/-- Dirichlet character `chi : Z -> C` modulo `N >= 1`. -/
def IsDirichletCharMod (N : ℕ) (chi : ℤ → ℂ) : Prop :=
  1 ≤ N ∧
    chi 1 = 1 ∧
    (∀ a b : ℤ, chi (a * b) = chi a * chi b) ∧
    (∀ a : ℤ, chi (a + (N : ℤ)) = chi a) ∧
    ∀ a : ℤ, ¬ Int.gcd a (N : ℤ) = 1 → chi a = 0

/-- Dirichlet character `chi` modulo `N` of exact multiplicative order `3` (cubic Nebentypus). -/
def IsCubicDirichletChar (N : ℕ) (chi : ℤ → ℂ) : Prop :=
  IsDirichletCharMod N chi ∧
    (∀ a : ℤ, Int.gcd a (N : ℤ) = 1 → chi a ^ 3 = 1) ∧
    ∃ a : ℤ, Int.gcd a (N : ℤ) = 1 ∧ chi a ≠ 1

/-- Holomorphic weight-`2` cusp form in `S_2(Gamma_0(N), chi)` (hence in `S_2(Gamma_1(N))`). -/
def IsWeightTwoCuspForm (N : ℕ) (chi : ℤ → ℂ) (f : ℂ → ℂ) : Prop :=
  IsDirichletCharMod N chi ∧
    DifferentiableOn ℂ f UpperHalfPlaneSet ∧
    (∀ gamma : Matrix (Fin 2) (Fin 2) ℤ, InGamma0 N gamma →
      ∀ tau ∈ UpperHalfPlaneSet, slashTwo f gamma tau = chi (gamma 1 1) * f tau) ∧
    ∀ gamma : Matrix (Fin 2) (Fin 2) ℤ, IsSL2Z gamma →
      ∃ C c y0 : ℝ, 0 < C ∧ 0 < c ∧ 0 < y0 ∧
        ∀ tau ∈ UpperHalfPlaneSet, y0 ≤ tau.im →
          ‖slashTwo f gamma tau‖ ≤ C * Real.exp (-c * tau.im)

/-- Convergent Fourier expansion `f(tau) = sum_{n >= 0} a_n * exp(2 * pi * i * n * tau)` on `H`. -/
def HasFourierExpansion (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ tau ∈ UpperHalfPlaneSet,
    HasSum (fun n : ℕ => a n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * tau))
      (f tau)

/-- Normalized weight-`2` Hecke eigenform in `S_2(Gamma_0(N), chi)`. -/
def IsNormalizedHeckeEigenform (N : ℕ) (chi : ℤ → ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  IsWeightTwoCuspForm N chi f ∧
    HasFourierExpansion f a ∧
    a 0 = 0 ∧
    a 1 = 1 ∧
    (∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) ∧
    ∀ q k : ℕ, Nat.Prime q →
      a (q ^ (k + 2)) = a q * a (q ^ (k + 1)) - chi (q : ℤ) * (q : ℂ) * a (q ^ k)

/-- Weight-`2` newform of exact minimal level `N` and Nebentypus `chi` (Atkin--Lehner--Li). -/
def IsWeightTwoNewform (N : ℕ) (chi : ℤ → ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  IsNormalizedHeckeEigenform N chi f a ∧
    ∀ M : ℕ, M ∣ N → M < N →
      ∀ (chi' : ℤ → ℂ) (g : ℂ → ℂ) (b : ℕ → ℂ),
        IsNormalizedHeckeEigenform M chi' g b →
        ¬ ∀ n : ℕ, Nat.Coprime n N → b n = a n

/-- Rational cusp `gamma * 0 = b / d` for `gamma = [[a, b], [c, d]]`. -/
def cuspRational (gamma : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (gamma 0 1 : ℚ) / (gamma 1 1 : ℚ)

/-- Oldform cusp period integral `int_0^r f(p^k * tau) dtau` along vertical upper-half-plane
geodesics from `0` and `r` to `i * infty`. -/
noncomputable def oldformCuspPeriod (f : ℂ → ℂ) (p : ℕ) (k : ℤ) (r : ℚ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ),
    Complex.I *
      (f ((((p : ℝ) ^ k * y : ℝ) : ℂ) * Complex.I) -
        f ((((p : ℝ) ^ k : ℝ) : ℂ) * ((r : ℂ) + (y : ℂ) * Complex.I)))

/-- Normalized cusp period `P_f(r) = 2 * pi * i * int_0^r f(tau) dtau`. -/
noncomputable def normalizedPeriod (f : ℂ → ℂ) (r : ℚ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I *
    ∫ y in Set.Ioi (0 : ℝ),
      Complex.I * (f ((y : ℂ) * Complex.I) - f ((r : ℂ) + (y : ℂ) * Complex.I))

/-- Primary split Eisenstein factor `varpi = 1 + 3 * omega` of `p = 7` (`N(varpi) = 7`). -/
def varpi7 : ℤ × ℤ :=
  (1, 3)

/-- Conjugate split Eisenstein factor `conj(varpi) = -2 - 3 * omega` of `p = 7`. -/
def varpi7Conj : ℤ × ℤ :=
  (-2, -3)

/-- Exact conductor generator `3 * varpi = 3 + 9 * omega` (`N = 63`, modular level `189`). -/
def conductor7 : ℤ × ℤ :=
  (3, 9)

/-- Conjugate exact conductor generator `3 * conj(varpi) = -6 - 9 * omega` (`N = 63`). -/
def conductor7Conj : ℤ × ℤ :=
  (-6, -9)

/-- Eisenstein-integer values of the primitive even cubic Dirichlet character `eps_7` modulo `7`
(`eps_7(3) = omega^2`, `eps_7(2) = omega`, `eps_7(u) = conj((u / varpi)_3)`). -/
def eps7Int (u : ℤ) : ℤ × ℤ :=
  if u % 7 = 0 then (0, 0)
  else if u % 7 = 1 ∨ u % 7 = 6 then (1, 0)
  else if u % 7 = 3 ∨ u % 7 = 4 then (-1, -1)
  else (0, 1)

/-- The cubic Nebentypus character `eps_7` of conductor `7` induced to modulus `189`. -/
noncomputable def eps7 (u : ℤ) : ℂ :=
  if Int.gcd u 189 = 1 then eisensteinToComplex (eps7Int u) else 0

/-- Exact `Z[omega]`-valued Hecke character `psi` of `E : y^2 = x^3 + varpi^2 / 4` at `p = 7`:
for `x` coprime to `3 * varpi`, normalizing `u * x = (A, B) = (1, 0) (mod 3)` for the unique unit
`u` in `Z[omega]^x`, `psi(x) = eps_7(A + 2 * B) * (A + B * omega)`. -/
def heckeChar7Int (x : ℤ × ℤ) : ℤ × ℤ :=
  if (x.1 + x.2) % 3 = 0 ∨ (x.1 + 2 * x.2) % 7 = 0 then (0, 0)
  else if x.1 % 3 = 1 ∧ x.2 % 3 = 0 then
    eisensteinMul (eps7Int (x.1 + 2 * x.2)) x
  else if (-x.1) % 3 = 1 ∧ (-x.2) % 3 = 0 then
    eisensteinMul (eps7Int (-x.1 - 2 * x.2)) (-x.1, -x.2)
  else if (-x.2) % 3 = 1 ∧ (x.1 - x.2) % 3 = 0 then
    eisensteinMul (eps7Int (2 * x.1 - 3 * x.2)) (-x.2, x.1 - x.2)
  else if x.2 % 3 = 1 ∧ (x.2 - x.1) % 3 = 0 then
    eisensteinMul (eps7Int (3 * x.2 - 2 * x.1)) (x.2, x.2 - x.1)
  else if (x.2 - x.1) % 3 = 1 ∧ (-x.1) % 3 = 0 then
    eisensteinMul (eps7Int (x.2 - 3 * x.1)) (x.2 - x.1, -x.1)
  else
    eisensteinMul (eps7Int (3 * x.1 - x.2)) (x.1 - x.2, x.1)

/-- Complex-valued Hecke character `psi` of `E : y^2 = x^3 + varpi^2 / 4` at
`varpi = 1 + 3 * omega`. -/
noncomputable def heckeChar7 (x : ℤ × ℤ) : ℂ :=
  eisensteinToComplex (heckeChar7Int x)

/-- Complex-valued Hecke character of `E' : y^2 = x^3 + conj(varpi)^2 / 4` at
`conj(varpi) = -2 - 3 * omega`. -/
noncomputable def heckeChar7Conj (x : ℤ × ℤ) : ℂ :=
  eisensteinToComplex (eisensteinConj (heckeChar7Int (eisensteinConj x)))

/-- Fourier coefficients `a_n` of the weight-`2` CM Hecke theta newform `f_psi` of level `189`. -/
noncomputable def heckeCoeff7 (n : ℕ) : ℂ :=
  if n = 0 then 0
  else
    (∑ x ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        (fun x => eisensteinNorm x = (n : ℤ)),
      heckeChar7 x) / 6

/-- Fourier coefficients `conj(a_n)` of the conjugate CM Hecke theta newform of level `189`. -/
noncomputable def heckeCoeff7Conj (n : ℕ) : ℂ :=
  starRingEnd ℂ (heckeCoeff7 n)

/-- The weight-`2` CM Hecke theta newform `f_psi in S_2^{new}(Gamma_0(189), eps_7)`. -/
noncomputable def heckeTheta7 (tau : ℂ) : ℂ :=
  ∑' n : ℕ, heckeCoeff7 n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * tau)

/-- The conjugate weight-`2` CM Hecke theta newform in `S_2^{new}(Gamma_0(189), conj(eps_7))`. -/
noncomputable def heckeTheta7Conj (tau : ℂ) : ℂ :=
  ∑' n : ℕ, heckeCoeff7Conj n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * tau)

/-- Fundamental CM period `Omega = (1 + 2 * omega) * (2 * pi * i) * int_0^{i*infty} f_psi(tau) dtau`
(`= -i * sqrt(3) * L(f_psi, 1)`), normalizing all prime-to-`7` cusp periods of `f_psi` into
`Z[omega]`. -/
noncomputable def cmFundamentalPeriod : ℂ :=
  eisensteinToComplex (1, 2) * (2 * (Real.pi : ℂ) * Complex.I) *
    ∫ y in Set.Ioi (0 : ℝ), Complex.I * heckeTheta7 ((y : ℂ) * Complex.I)

/-- The `96`-entry base table of `3 * xi_tilde` on the Atkin--Lehner--twist quotient
`(P^1(Z / 27 Z) / C_3) x P^1(Z / 7 Z)` (`64` nonzero entries, all in a `12`-element subset of
`Z[omega]`). -/
def maninBase96 (idx : ℕ) : ℤ × ℤ :=
  match idx with
  | 3 | 12 | 21 | 33 | 50 | 59 | 61 | 76 | 94 => (-3, -3)
  | 5 | 14 | 22 | 25 | 34 | 36 | 43 | 52 | 74 | 83 => (-3, 0)
  | 16 | 24 | 64 => (-2, -1)
  | 7 | 15 | 23 | 39 | 79 | 95 => (-1, -2)
  | 11 | 30 | 42 | 46 | 68 | 69 | 90 => (0, -3)
  | 13 | 18 | 27 | 53 | 65 => (0, 3)
  | 32 | 40 | 48 => (1, -1)
  | 0 | 8 | 56 | 72 | 80 | 88 => (1, 2)
  | 31 | 47 | 55 | 63 | 71 | 87 => (2, 1)
  | 19 | 57 | 58 | 66 | 85 | 89 => (3, 0)
  | 35 | 44 | 84 => (3, 3)
  | _ => (0, 0)

/-- Exact `Z[omega]` value of `3 / Omega` times the `eps_7`-twisted Manin symbol `xi(c, d)` of
`f_psi` for any primitive pair `(c, d)` modulo `189`, assembling all `288` orbits via `C_3 x eps_7`
equivariance. -/
def maninSymbol189 (c d : ℤ) : ℤ × ℤ :=
  let p3 : ℕ × (ℤ × ℤ) :=
    if c % 3 ≠ 0 then
      let r27 := d * (c ^ 17 % 27) % 27
      let q := r27 / 9
      ((r27 % 9).toNat, if q % 3 = 0 then (1, 0) else if q % 3 = 1 then (0, 1) else (-1, -1))
    else
      let r9 := (c * (d ^ 17 % 27) % 27) / 3
      let q := -(r9 / 3)
      (9 + (r9 % 3).toNat, if q % 3 = 0 then (1, 0) else if q % 3 = 1 then (0, 1) else (-1, -1))
  let p7 : ℕ × (ℤ × ℤ) :=
    if c % 7 ≠ 0 then
      ((d * (c ^ 5 % 7) % 7).toNat, eps7Int c)
    else
      (7, eps7Int d)
  eisensteinMul (eisensteinMul p3.2 p7.2) (maninBase96 (p3.1 * 8 + p7.1))

/-- Minimal positive-denominator counterexample `[[190, 51], [7749, 2080]]` in `Gamma_1(189)`
(`gamma * 0 = 51 / 2080`). -/
def gammaMinPos : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 190 51 7749 2080

/-- Conjugate counterexample `[[190, -51], [-7749, 2080]]` in `Gamma_1(189)` refuting oldform
period vanishing for the second split factor `conj(varpi) = -2 - 3 * omega` of `p = 7`. -/
def gammaMinNeg : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 190 (-51) (-7749) 2080

/-- Absolute minimal-`|d|` counterexample `[[11152, 121], [-156681, -1700]]` in `Gamma_1(189)`
(`gamma * 0 = -121 / 1700`). -/
def gammaMinAbs : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 11152 121 (-156681) (-1700)

/-- The `12` exact nonzero Eisenstein values `P_{f_psi}(7^j * 51 / 2080) / Omega`
(`0 <= j < 12`). -/
def orbitPos12 (j : ℕ) : ℤ × ℤ :=
  match j % 12 with
  | 0 => (-1, 0)
  | 1 => (-1, -2)
  | 2 => (0, -1)
  | 3 => (0, -1)
  | 4 => (-1, -1)
  | 5 => (-2, 0)
  | 6 => (-1, -1)
  | 7 => (-1, -2)
  | 8 => (0, -1)
  | 9 => (-1, -2)
  | 10 => (1, -1)
  | _ => (1, 0)

/-- The `16` exact nonzero Eisenstein values `P_{f_psi}(-7^j * 121 / 1700) / Omega`
(`0 <= j < 16`). -/
def orbitAbs16 (j : ℕ) : ℤ × ℤ :=
  match j % 16 with
  | 0 => (-1, -1)
  | 1 => (-1, -2)
  | 2 => (0, -1)
  | 3 => (-1, -1)
  | 4 => (0, -1)
  | 5 => (-1, -1)
  | 6 => (-2, -1)
  | 7 => (-1, -1)
  | 8 => (-2, -1)
  | 9 => (-1, -2)
  | 10 => (1, -1)
  | 11 => (0, -1)
  | 12 => (1, -1)
  | 13 => (0, -1)
  | 14 => (-1, -1)
  | _ => (0, -1)

/-- Principal (trivial) Dirichlet character modulo `N`. -/
def trivialCharMod (N : ℕ) (a : ℤ) : ℂ :=
  if Int.gcd a (N : ℤ) = 1 then 1 else 0

/-- Dedekind eta function `eta(tau) = exp(pi * i * tau / 12) * prod_{n >= 1} (1 - q^n)` on `H`. -/
noncomputable def dedekindEta (tau : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * tau / 12) *
    ∏' n : ℕ, (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * tau))

/-- The weight-`2` newform `f_11(tau) = eta(tau)^2 * eta(11 * tau)^2` in
`S_2^{new}(Gamma_0(11))`. -/
noncomputable def newform11 (tau : ℂ) : ℂ :=
  dedekindEta tau ^ 2 * dedekindEta (11 * tau) ^ 2

/-- Coefficient of `q^k` in `prod_{m >= 1} (1 - q^m)^2` via Euler's pentagonal number theorem. -/
def etaSqCoeff (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 * k + 1),
    ∑ j ∈ Finset.range (2 * k + 1),
      let a : ℤ := (i : ℤ) - (k : ℤ)
      let b : ℤ := (j : ℤ) - (k : ℤ)
      if a * (3 * a - 1) + b * (3 * b - 1) = 2 * (k : ℤ) then (-1 : ℤ) ^ (a + b).natAbs else 0

/-- Exact integer Fourier coefficients of `f_11(tau) = sum_{n >= 1} c_n * q^n`. -/
def newform11Coeff (n : ℕ) : ℤ :=
  if n = 0 then 0
  else ∑ j ∈ Finset.range ((n - 1) / 11 + 1), etaSqCoeff (n - 1 - 11 * j) * etaSqCoeff j

/-- Real plus-period `Omega_11^+ = 5 * L(f_11, 1) = 10 * pi * int_0^infty Re(f_11(i * y)) dy > 0`
of `X_0(11)`. -/
noncomputable def omega11Plus : ℝ :=
  10 * Real.pi * ∫ y in Set.Ioi (0 : ℝ), (newform11 ((y : ℂ) * Complex.I)).re

/-- Real minus-period `Omega_11^- = Im(P_{f_11}(1 / 3)) > 0` of `X_0(11)`. -/
noncomputable def omega11Minus : ℝ :=
  (normalizedPeriod newform11 (1 / 3)).im

/-- Counterexample matrix `gamma_11 = [[23, 5], [55, 12]]` in `Gamma_1(11)` (`gamma_11 * 0 = 5/12`)
for the general weight-`2` newform `f_11`. -/
def gamma11 : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 23 5 55 12

private def p1_c := eisensteinNorm
private def p1_b := eisensteinMul
private def p1_ab := eisensteinAdd
private def p1_L := eisensteinSub
private def p1_e := eisensteinConj
private noncomputable def p1_i := eisensteinToComplex
private def p1_j := heckeChar7Int
private def p1_l := eps7Int
private def p1_k := varpi7
private def p1_0 := conductor7
private theorem p1_V : Nat.Prime 3 := Nat.prime_three
private theorem p1_M : Nat.Prime 7 := Nat.prime_def_lt'.mpr ⟨by omega, fun m _ _ _ => by
 interval_cases m <;> omega⟩
private theorem p1_E (a : ℤ) : p1_i (a, 0) = a := by simp [p1_i, eisensteinToComplex]
private theorem p1_ah (x y) : p1_i (p1_b x y) = p1_i x * p1_i y := by
 have s : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
 have w : omegaComplex ^ 2 = -omegaComplex - 1 := by
  dsimp [omegaComplex]; linear_combination (Complex.I ^ 2 * s + 3 * Complex.I_sq) / 4
 simp only [p1_i, p1_b, eisensteinToComplex, eisensteinMul, Int.cast_sub, Int.cast_add,
  Int.cast_mul]; linear_combination -(x.2 : ℂ) * y.2 * w
private theorem p1_ai (x) : starRingEnd ℂ (p1_i x) = p1_i (p1_e x) := by
 simp only [p1_i, p1_e, eisensteinToComplex, eisensteinConj, omegaComplex, map_add, map_mul,
  map_intCast, map_div₀, map_neg, map_one, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
  Int.cast_sub, Int.cast_neg]; ring1
private theorem p1_aN {x y} (h : p1_i x = p1_i y) : x = y := by
 have i : x.2 = y.2 := by
  simpa [p1_i, eisensteinToComplex, omegaComplex, div_eq_mul_inv] using congrArg Complex.im h
 dsimp [p1_i, eisensteinToComplex] at h; rw [i] at h; exact Prod.ext (Int.cast_injective
  (add_right_cancel h)) i
private noncomputable def p1_h : Subring ℂ where
 carrier := Set.range p1_i
 mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, p1_ah x y⟩
 one_mem' := ⟨(1, 0), by simpa using p1_E 1⟩
 add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨p1_ab x y, by
  simp [p1_i, p1_ab, eisensteinToComplex, eisensteinAdd]; ring1⟩
 zero_mem' := ⟨(0, 0), by simpa using p1_E 0⟩
 neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, by simp [p1_i, eisensteinToComplex]; ring1⟩
private noncomputable def p1_a (x : ℤ × ℤ) : p1_h := ⟨p1_i x, x, rfl⟩
private theorem p1_p {x y} (h : p1_a x = p1_a y) : x = y := p1_aN (congrArg Subtype.val h)
private noncomputable def p1_n (z : p1_h) : ℤ × ℤ :=
 let b := ⌊2 * z.1.im / Real.sqrt 3⌋; (⌊z.1.re + (b : ℝ) / 2⌋, b)
private theorem p1_aO (x) : p1_n (p1_a x) = x := by
 have : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
 have b : 2 * (p1_a x).1.im / Real.sqrt 3 = x.2 := by
  simp [p1_a, p1_i, eisensteinToComplex, omegaComplex, div_eq_mul_inv]; field_simp
 dsimp [p1_n]; rw [b, Int.floor_intCast, show (p1_a x).1.re + (x.2 : ℝ) / 2 = x.1 by
  simp [p1_a, p1_i, eisensteinToComplex, omegaComplex, div_eq_mul_inv], Int.floor_intCast]
private theorem p1_r (z : p1_h) : p1_a (p1_n z) = z := by
 rcases z with ⟨_, x, rfl⟩; exact congrArg p1_a (p1_aO x)
private theorem p1_t (a : ℤ) : p1_a (a, 0) = a := Subtype.ext (p1_E a)
private theorem p1_C : p1_a (0, 0) = 0 := by simpa using p1_t 0
private theorem p1_w : p1_a (1, 0) = 1 := by simpa using p1_t 1
private theorem p1_aj (x y) : p1_a (p1_ab x y) = p1_a x + p1_a y := Subtype.ext (by
 simp [p1_a, p1_i, p1_ab, eisensteinToComplex, eisensteinAdd]; ring1)
private theorem p1_aw (x) : p1_a (-x) = -p1_a x := Subtype.ext (by
 simp [p1_a, p1_i, eisensteinToComplex]; ring1)
private theorem p1_W (x y) : p1_a (p1_L x y) = p1_a x - p1_a y := Subtype.ext (by
 simp [p1_a, p1_i, p1_L, eisensteinToComplex, eisensteinSub]; ring1)
private theorem p1_f (x y) : p1_a (p1_b x y) = p1_a x * p1_a y := Subtype.ext (p1_ah x y)
private noncomputable def p1_g : p1_h →+* p1_h := ⟨⟨⟨fun z => ⟨starRingEnd ℂ z.1, let ⟨_, x, h⟩ :=
 z; ⟨_, h ▸ (p1_ai x).symm⟩⟩, Subtype.ext (map_one _)⟩, fun _ _ => Subtype.ext (map_mul _ _ _)⟩,
 Subtype.ext (map_zero _), fun _ _ => Subtype.ext (map_add _ _ _)⟩
private theorem p1_x (x) : p1_a (p1_e x) = p1_g (p1_a x) := Subtype.ext (p1_ai x).symm
private theorem p1_1 (z : p1_h) : p1_g (p1_g z) = z := Subtype.ext (starRingEnd_self_apply _)
private theorem p1_y (x) : p1_e (p1_e x) = x := p1_p (by rw [p1_x, p1_x, p1_1])
private theorem p1_aP (x) : p1_b x (p1_e x) = (p1_c x, 0) := by
 ext <;> dsimp [p1_b, p1_e, p1_c, eisensteinMul, eisensteinConj, eisensteinNorm] <;> ring1
private theorem p1_N (x) : p1_a x * p1_g (p1_a x) = p1_c x := by
 rw [← p1_x, ← p1_f, p1_aP, p1_t]
private theorem p1_D (x y) : p1_c (p1_b x y) = p1_c x * p1_c y := by
 dsimp [p1_c, p1_b, eisensteinNorm, eisensteinMul]; ring1
private theorem p1_z (x) : p1_c (p1_e x) = p1_c x := by
 dsimp [p1_c, p1_e, eisensteinNorm, eisensteinConj]; ring1
private theorem p1_K (a : ℤ) : p1_c (a, 0) = a ^ 2 := by dsimp [p1_c, eisensteinNorm]; ring1
private theorem p1_aq (x) : 4 * p1_c x = (2 * x.1 - x.2) ^ 2 + 3 * x.2 ^ 2 := by
 dsimp [p1_c, eisensteinNorm]; ring1
private theorem p1_O (x) : 0 ≤ p1_c x := by
 linarith [p1_aq x, sq_nonneg (2 * x.1 - x.2), sq_nonneg x.2]
private theorem p1_ar {x} (h : x ≠ (0, 0)) : 0 < p1_c x := (p1_O x).lt_of_ne' fun z => by
 have h2 : x.2 = 0 :=
  sq_eq_zero_iff.mp (by
   have := p1_aq x; have := sq_nonneg (2 * x.1 - x.2); have := sq_nonneg x.2; omega)
 have h1 : (2 * x.1 - x.2) ^ 2 = 0 := by have := p1_aq x; rw [h2] at this ⊢; omega
 exact h (Prod.ext (by have := sq_eq_zero_iff.mp h1; omega) h2)
private theorem p1_aX {x} {n : ℤ} (N : 0 ≤ n) (X : p1_c x = n) : -n ≤ x.1 ∧ x.1 ≤ n ∧ -n ≤ x.2 ∧ x.2
 ≤ n := by
 have b y (h : p1_c y = n) : -n ≤ y.2 ∧ y.2 ≤ n := by
  have : 3 * y.2 ^ 2 ≤ 3 * n ^ 2 + 2 := by
   rcases (show n = 0 ∨ 1 ≤ n by omega) with rfl | hn
   · have := p1_aq y; have := sq_nonneg (2 * y.1 - y.2); omega
   · have := p1_aq y; have := sq_nonneg (2 * y.1 - y.2)
     have h3 : 2 * n ≤ n ^ 2 + 1 := by
      have h0 := sq_nonneg (n - 1)
      have eq : (n - 1) ^ 2 = n ^ 2 - 2 * n + 1 := by ring1
      omega
     omega
  have : y.2 ^ 2 ≤ n ^ 2 := by omega
  exact abs_le_of_sq_le_sq' this N
 have s := b (x.2, x.1) (by rw [← X]; dsimp [p1_c, eisensteinNorm]; ring1); exact ⟨s.1, s.2, b x X⟩
private theorem p1_o (x y) : EisensteinDvd x y ↔ p1_a x ∣ p1_a y := ⟨fun ⟨z, h⟩ => ⟨p1_a z, h ▸ p1_f
 x z⟩, fun ⟨z, h⟩ => ⟨p1_n z, p1_p (by change _ = p1_a (p1_b _ _); rw [h, p1_f, p1_r])⟩⟩
private theorem p1_F {x y} (h : p1_a x ∣ p1_a y) : p1_c x ∣ p1_c y := by
 rcases (p1_o x y).mpr h with ⟨z, rfl⟩; exact ⟨p1_c z, p1_D x z⟩
private theorem p1_3 {u} (h : p1_c u = 1) : p1_a u * p1_g (p1_a u) = 1 := by
 rw [p1_N, h, Int.cast_one]
private theorem p1_G (u) : p1_c u = 1 ↔ IsUnit (p1_a u) := ⟨fun h => isUnit_iff_exists_inv.mpr ⟨_,
 p1_3 h⟩, fun h => Int.eq_one_of_dvd_one (p1_O u) (p1_F (p1_w.symm ▸ h.dvd : p1_a u ∣ p1_a (1, 0)))⟩
private theorem p1_ax (u) : p1_c u = 1 ↔ u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) ∨ u =
 (1, 1) ∨ u = (-1, -1) := ⟨fun h => by
   rcases u with ⟨a, b⟩; rcases p1_aX (by omega) h with ⟨_, _, _, _⟩
   change a ^ 2 - a * b + b ^ 2 = 1 at h
   rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl <;>
    rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl <;> simp at h ⊢,
  fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩
private theorem p1_ac {x y} (X : x ≠ (0, 0)) (D : p1_a x ∣ p1_a y) (N : p1_c x = p1_c y) : ∃ u, p1_c
 u = 1 ∧ y = p1_b u x := by
 rcases (p1_o x y).mpr D with ⟨u, rfl⟩; have m := p1_D x u; exact ⟨u, by
  dsimp [p1_b] at m; exact mul_left_cancel₀ (p1_ar X).ne' (by omega), p1_p (by
   change p1_a (p1_b x u) = _; simp [p1_f, mul_comm])⟩
private theorem p1_ad (a : ℤ) (x) : p1_a (a, 0) ∣ p1_a x ↔ a ∣ x.1 ∧ a ∣ x.2 := by
 rw [← p1_o]; exact ⟨fun ⟨_, h⟩ => by simp [h, eisensteinMul], fun ⟨⟨c, e⟩, ⟨d, f⟩⟩ => ⟨(c, d), by
  ext <;> simp [eisensteinMul, e, f]⟩⟩
private theorem p1_aY (x y) : ∃ g, p1_a g ∣ p1_a x ∧ p1_a g ∣ p1_a y ∧ ∃ a b, p1_a g = a * p1_a x +
 b * p1_a y := by
 suffices H : ∀ m x y, (p1_c y).toNat = m → ∃ g, p1_a g ∣ p1_a x ∧ p1_a g ∣ p1_a y ∧ ∃ a b, p1_a g =
  a * p1_a x + b * p1_a y from H _ x y rfl
 intro m; refine Nat.strong_induction_on m fun m i x y M => ?_; subst M; by_cases Y : y = (0, 0)
 · exact ⟨x, dvd_rfl, by simp [Y, p1_C], 1, 0, by simp⟩
 · let n := p1_c y; have P := p1_ar Y; let w := p1_b x (p1_e y)
   let f u := (2 * u + n) / (2 * n); let q := (f w.1, f w.2); let r := p1_L x (p1_b y q)
   let c := w.1 - n * q.1; let d := w.2 - n * q.2; have B u : (2 * (u - n * f u)) ^ 2 ≤ n ^ 2 := by
    rw [sq_le_sq, abs_of_pos P]
    have h2 : (2 * u + n) % (2 * n) + 2 * (n * f u) = 2 * u + n := by
     simpa only [mul_assoc] using Int.emod_add_mul_ediv (2 * u + n) (2 * n)
    have := Int.emod_nonneg (2 * u + n) (by omega : 2 * n ≠ 0)
    have := Int.emod_lt_of_pos (2 * u + n) (by omega : 0 < 2 * n)
    exact abs_le.mpr ⟨by omega, by omega⟩
   have : p1_c r * n = c ^ 2 - c * d + d ^ 2 := by
    dsimp only [n]; rw [← p1_z y, ← p1_D, show p1_b r (p1_e y) = (c, d) by
     ext <;> dsimp [r, w, c, d, n, p1_L, p1_b, p1_e, p1_c, eisensteinSub, eisensteinMul,
      eisensteinConj, eisensteinNorm] <;> ring1]; rfl
   have hcd : p1_c r * n < n * n := by
    have h1 : (2 * c) ^ 2 ≤ n ^ 2 := B w.1
    have h2 : (2 * d) ^ 2 ≤ n ^ 2 := B w.2
    have h1 : 4 * c ^ 2 ≤ n ^ 2 := by linear_combination B w.1
    have h2 : 4 * d ^ 2 ≤ n ^ 2 := by linear_combination B w.2
    have h3 : -4 * (c * d) ≤ 2 * c ^ 2 + 2 * d ^ 2 := by
     have : 0 ≤ 2 * (c + d) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
     have eq : 2 * (c + d) ^ 2 = 2 * c ^ 2 + 2 * d ^ 2 + 4 * (c * d) := by ring1
     omega
    have h4 : 4 * (p1_c r * n) = 4 * c ^ 2 - 4 * (c * d) + 4 * d ^ 2 := by
     linear_combination 4 * ‹p1_c r * n = c ^ 2 - c * d + d ^ 2›
    have : 0 < n ^ 2 := sq_pos_of_pos P; rw [← sq]; omega
   have hr : p1_c r < n := lt_of_mul_lt_mul_right hcd P.le
   have E : p1_a r = p1_a x - p1_a y * p1_a q := by rw [p1_W, p1_f]
   rcases i _ ((Int.toNat_lt_toNat P).mpr hr) y r rfl with ⟨g, u, v, a,
    b, e⟩; exact ⟨g, (eq_add_of_sub_eq' E.symm) ▸ dvd_add (dvd_mul_of_dvd_left u _) v, u, b, a - b *
    p1_a q, by rw [e, E]; ring1⟩
private theorem p1_ay {p x} (I : Irreducible (p1_a p)) (h : ¬ p1_a p ∣ p1_a x) : IsCoprime (p1_a p)
 (p1_a x) := by
 rcases p1_aY p x with ⟨g, ⟨c, C⟩, d, a, b, e⟩; rcases ((I.isUnit_or_isUnit C).resolve_right fun u
  => h (dvd_trans (Associated.symm ⟨u.unit, C.symm⟩).dvd d)).exists_left_inv with ⟨v, V⟩; exact ⟨v *
  a, v * b, by rw [← V, e]; ring1⟩
private theorem p1_aZ (p) : IsEisensteinPrime p ↔ Prime (p1_a p) := ⟨fun ⟨z, u, d⟩ => ⟨fun h => z
 (p1_p (h.trans p1_C.symm)), mt (p1_G p).mpr u, fun a b h => (d (p1_n a) (p1_n b) ((p1_o _ _).mpr
 (by
    change p1_a p ∣ p1_a (p1_b _ _); rwa [p1_f, p1_r, p1_r]))).imp
    (fun g => p1_r a ▸ (p1_o _ _).mp g) fun g => p1_r b ▸ (p1_o _ _).mp g⟩,
  fun ⟨z, u, d⟩ => ⟨fun h => z (h ▸ p1_C), mt (p1_G p).mp u, fun x y h => (d _ _ (p1_f x y ▸ (p1_o _
   _).mp h)).imp (p1_o _ _).mpr (p1_o _ _).mpr⟩⟩
private theorem p1_a0 {p} (I : Irreducible (p1_a p)) : Prime (p1_a p) := ⟨I.ne_zero, I.not_isUnit,
 fun _ _ _ => or_iff_not_imp_left.mpr fun _ => (p1_ay I (by rwa [p1_r])).dvd_of_dvd_mul_left (by
 rwa [p1_r])⟩
private theorem p1_a1 (a b : p1_h) : (p1_c (p1_n a)).toNat * (p1_c (p1_n b)).toNat = (p1_c (p1_n (a
 * b))).toNat ∧ ∀ z, (p1_c (p1_n z)).toNat = 1 → IsUnit z := ⟨by
 rw [← Int.toNat_mul (p1_O _) (p1_O _), ← p1_D, show p1_b (p1_n a) (p1_n b) = p1_n (a * b) from p1_p
  (by simp [p1_f, p1_r])], fun z _ => p1_r z ▸ (p1_G _).mp (show p1_c _ = 1 by
  have := p1_O (p1_n z); omega)⟩
private theorem p1_X {p} {q : ℕ} (Q : Nat.Prime q) (N : p1_c p = q) : Prime (p1_a p) := p1_a0 ⟨mt
 (p1_G p).mpr (by have := Q.two_le; omega), fun a b e => by
  rcases p1_a1 a b with ⟨m, u⟩; rw [← e, p1_aO, N, Int.toNat_natCast] at m
  refine (Q.eq_one_or_self_of_dvd _ ⟨_, m.symm⟩).imp (u a) fun ha => u b ?_
  exact Nat.eq_of_mul_eq_mul_left Q.pos (by rw [ha] at m; omega)⟩
private theorem p1_a2 {x} (X : x ≠ (0, 0)) (U : ¬ IsUnit (p1_a x)) : ∃ p, Prime (p1_a p) ∧ p1_a p ∣
 p1_a x := by
 suffices H : ∀ m x, (p1_c x).toNat = m → x ≠ (0, 0) → ¬ IsUnit (p1_a x) → ∃ p, Prime (p1_a p) ∧
  p1_a p ∣ p1_a x from H _ x rfl X U
 intro m; refine Nat.strong_induction_on m fun m i x M X U => ?_
 by_cases I : Irreducible (p1_a x); · exact ⟨x, p1_a0 I, dvd_rfl⟩
 · by_contra h; refine I ⟨U, fun a b e => or_iff_not_imp_left.mpr fun r => by_contra fun s => ?_⟩
   rcases p1_a1 a b with ⟨k, u⟩; rw [← e, p1_aO, M] at k
   have g {z} : z ∣ p1_a x → ¬ IsUnit z → 2 ≤ (p1_c (p1_n z)).toNat := fun ⟨_, w⟩ t => by
    have := p1_ar (x := p1_n z) fun o => X (p1_p (by
     rwa [← p1_r z, o, p1_C, zero_mul, ← p1_C] at w)); have := mt (u z) t; omega
   have l := g ⟨b, e⟩ r; have := g ⟨a, e.trans (mul_comm a b)⟩ s
   rcases i _ (lt_of_lt_of_le (by omega)
    (k ▸ Nat.mul_le_mul_left _ this)) (p1_n a) rfl
    (fun o => by simp [o, p1_c, eisensteinNorm] at l)
    (by rwa [p1_r]) with ⟨p, P, d⟩
   exact h ⟨p, P, e ▸ dvd_mul_of_dvd_left (p1_r a ▸ d) b⟩
private theorem p1_aQ {q : ℕ} (Q : Nat.Prime q) {a : ZMod q} (A : a ≠ 0) : ∃ b, a * b = 1 := by
 let _ : NeZero q := ⟨Q.ne_zero⟩; have : a.val ≠ 0 := fun e => A (by
  rw [← a.natCast_zmod_val, e, Nat.cast_zero]); have g := (Q.coprime_iff_not_dvd.mpr fun d =>
  not_le.mpr a.val_lt (Nat.le_of_dvd (by omega) d)).symm
 have h := congrArg (Int.cast : ℤ → ZMod q) (Nat.gcd_eq_gcd_ab a.val q).symm
 simp only [g.gcd_eq_one, Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
  ZMod.natCast_self, zero_mul, add_zero, a.natCast_zmod_val] at h; exact ⟨_, h⟩
private theorem p1_a3 {q : ℕ} (Q : Nat.Prime q) {P : Prop} (H : ∀ {F : Type} [Field F] [Fintype F]
 [DecidableEq F], (ZMod q ≃+* F) → Fintype.card F = q → P) : P :=
 let _ : NeZero q := ⟨Q.ne_zero⟩
 @H (ZMod q) (IsField.toField ⟨⟨0, 1, fun e => by
  have := @ZMod.val_one q ⟨Q.one_lt⟩; rw [← e, ZMod.val_zero] at this; omega⟩,
  mul_comm, p1_aQ Q⟩) inferInstance inferInstance (RingEquiv.refl _) (ZMod.card q)
private theorem p1_ak {R : Type*} [NonAssocSemiring R] {q : ℕ} (Q : Nat.Prime q) (c : CharP R q) {P
 : Prop} (H : [Nontrivial R] → [NeZero q] → [Fact q.Prime] → [CharP R q] → Unit → P) : P := @H
 (CharP.nontrivial_of_char_ne_one Q.ne_one) ⟨Q.ne_zero⟩ ⟨Q⟩ c ()
private theorem p1_az {K : Type*} [Field K] [Fintype K] (c : Nat.card Kˣ = Fintype.card K - 1) : ∃ g
 : Kˣ, orderOf g = Fintype.card K - 1 ∧ (∀ {k}, 0 < k → k < Fintype.card K - 1 → (g : K) ^ k ≠ 1) ∧
 ∀ u, ∃ n : ℕ, g ^ n = u := by
 obtain ⟨g, G⟩ := IsCyclic.exists_generator (α := Kˣ)
 have o := (orderOf_eq_card_of_forall_mem_zpowers G).trans c
 exact ⟨g, o, fun h l e => not_le.mpr l (o ▸ Nat.le_of_dvd h (orderOf_dvd_iff_pow_eq_one.mpr
  (Units.ext (by push_cast; exact e)))), fun u => let ⟨z, e⟩ := G u; ⟨(z % orderOf g).toNat, e ▸ by
   have := Fintype.one_lt_card (α := K)
   rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by omega)), zpow_mod_orderOf]⟩⟩
private theorem p1_Y : Prime (p1_a p1_k) := p1_X p1_M rfl
private theorem p1_aA {p} (P : Prime (p1_a p)) (h : p1_a p ∣ p1_a (3, 0)) : Associated (p1_a (1,
 -1)) (p1_a p) := (P.associated_of_dvd (p1_X p1_V rfl) (P.dvd_of_dvd_pow ((P.dvd_or_dvd ((show p1_a
 (3, 0) = p1_a (1, 1) * p1_a (1, -1) ^ 2 by rw [sq, ← p1_f, ← p1_f]; rfl) ▸ h) ).resolve_left fun u
 => P.not_isUnit (isUnit_of_dvd_unit u ((p1_G (1, 1)).mp rfl))))).symm
private theorem p1_aR {p} (P : Prime (p1_a p)) : Associated (p1_a (1, -1)) (p1_a p) ∨ (∃ q : ℕ,
 Nat.Prime q ∧ q % 3 = 1 ∧ p1_c p = q) ∨ (∃ q : ℕ, Nat.Prime q ∧ q % 3 = 2 ∧ Associated (p1_a (q,
 0)) (p1_a p)) := by
 have z : p ≠ (0, 0) := fun h => P.ne_zero (h ▸ p1_C); let N := (p1_c p).toNat
 have E : (N : ℤ) = p1_c p := Int.toNat_of_nonneg (p1_O p)
 have D (m : ℕ) : m ≠ 0 → p1_a p ∣ m → ∃ q : ℕ, Nat.Prime q ∧ p1_a p ∣ p1_a (q, 0) :=
  Nat.strong_induction_on m fun m i M d => by
   by_cases h : m = 1; · exact (P.not_isUnit (isUnit_of_dvd_one (by simpa [h] using d))).elim
   · rcases Nat.exists_prime_and_dvd h with ⟨q, Q, k, rfl⟩
     have l : 0 < k := Nat.pos_of_ne_zero fun e => M (by simp [e]); exact (P.dvd_or_dvd
      (Nat.cast_mul (α := p1_h) q k ▸ d)).elim
      (fun g => ⟨q, Q, by rwa [p1_t, Int.cast_natCast]⟩)
      (i k (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right k Q.two_le)) l.ne')
 have := p1_ar z
 rcases D N (by omega) ⟨p1_g (p1_a p), by rw [p1_N, ← E, Int.cast_natCast]⟩ with ⟨q, Q, d⟩
 by_cases t : q % 3 = 0
 · rcases (Q.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero t)).resolve_left (by omega) with rfl
   exact Or.inl (p1_aA P d)
 · rcases (Nat.dvd_prime_pow Q).mp (Int.natCast_dvd_natCast.mp (show (N : ℤ) ∣ (q ^ 2 : ℕ) by
    simpa [← E, p1_K] using p1_F d)) with ⟨j, _, J⟩
   rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
   · exact (P.not_isUnit ((p1_G p).mp (by simp at J; omega))).elim
   · simp only [pow_one] at J; refine Or.inr (Or.inl ⟨q, Q, ?_, by omega⟩)
     set r := (2 * p.1 - p.2) % 3; have := p1_aq p
     have : r ^ 2 % 3 = (2 * p.1 - p.2) ^ 2 % 3 := (Int.mod_modEq _ 3).pow 2; rcases (show r = 0 ∨ r
      = 1 ∨ r = 2 by omega) with h | h | h <;> (rw [h] at this; omega)
   · rcases p1_ac z d (by rw [p1_K, ← E, J]; push_cast; rfl) with ⟨u, U, e⟩
     have A : Associated (p1_a p) (p1_a (q, 0)) := ⟨((p1_G u).mp U).unit, by
      simp [e, p1_f, mul_comm]⟩; refine (show q % 3 = 2 ∨ q % 3 = 1 by omega).elim (fun m => Or.inr
      (Or.inr ⟨q, Q, m, A.symm⟩))
      fun m => p1_a3 Q fun {F} _ _ _ i c => ?_
     let _ : NeZero q := ⟨Q.ne_zero⟩; rcases p1_az (K := F) (by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]) with ⟨g, o, n, _⟩; rw [c] at o
     have := Q.two_le; let v : F := g ^ ((q - 1) / 3); let w := (i.symm v).val
     have h : v ^ 3 = 1 := by
      rw [← pow_mul, show (q - 1) / 3 * 3 = q - 1 by
       omega, ← o, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
     have s : (v - 1) * (v ^ 2 + v + 1) = 0 := by linear_combination h
     have a := (ZMod.intCast_zmod_eq_zero_iff_dvd (p1_c (w, -1)) q).mp (by
      rw [show p1_c (w, -1) = (w : ℤ) ^ 2 + w + 1 by dsimp [p1_c, eisensteinNorm]; ring1]
      simpa [w, ZMod.natCast_zmod_val] using congrArg i.symm
       ((mul_eq_zero.mp s).resolve_left (sub_ne_zero.mpr (n (by omega) (by rw [c]; omega)))))
     rcases (A.prime P).dvd_or_dvd (show p1_a (q, 0) ∣ p1_a (w, -1) * p1_a (p1_e (w, -1)) by
      rw [← p1_f, p1_aP, p1_ad]; exact ⟨a, dvd_zero _⟩) with l | l <;>
      exact absurd (Int.le_of_dvd (by omega) (by
       simpa [p1_e, eisensteinConj] using ((p1_ad _ _).mp l).2 : (q : ℤ) ∣ 1)) (by omega)
private theorem p1_H (x) : p1_a (1, -1) ∣ p1_a x ↔ (x.1 + x.2) % 3 = 0 := by
 rw [← p1_o]; exact ⟨fun ⟨_, h⟩ => by
  rw [h]; dsimp [eisensteinMul]; omega, fun h => let k := (x.1 + x.2) / 3
  have hk : x.1 + x.2 = 3 * k := by omega
  ⟨(x.1 - k, k), Prod.ext (by dsimp [eisensteinMul]; omega) (by dsimp [eisensteinMul]; omega)⟩⟩
private theorem p1_Z (x) : p1_a p1_k ∣ p1_a x ↔ (x.1 + 2 * x.2) % 7 = 0 := by
 rw [← p1_o]; exact ⟨fun ⟨_, h⟩ => by
  rw [h]; dsimp [p1_k, varpi7, eisensteinMul]; omega, fun h => let k := (x.1 + 2 * x.2) / 7
  have hk : x.1 + 2 * x.2 = 7 * k := by omega
  ⟨(x.1 + 3 * x.2 - 9 * k, x.2 - 3 * k), Prod.ext
   (by dsimp [p1_k, varpi7, eisensteinMul]; omega) (by dsimp [p1_k, varpi7, eisensteinMul]; omega)⟩⟩
private theorem p1_al : p1_a p1_0 = p1_a p1_k * p1_a (3, 0) := by rw [← p1_f]; rfl
private theorem p1_a4 (x) : EisensteinCoprime x p1_0 ↔ (x.1 + x.2) % 3 ≠ 0 ∧ (x.1 + 2 * x.2) % 7 ≠ 0
 := by
 have c {q} (Q : Prime (p1_a q)) (k : p1_a q ∣ p1_a p1_0) (h : EisensteinCoprime x p1_0)
   (d : p1_a q ∣ p1_a x) := Q.not_isUnit ((p1_G _).mp (h _ ((p1_o _ _).mpr d) ((p1_o _ _).mpr k)))
 refine ⟨fun h => ⟨mt (p1_H x).mpr (c (p1_X p1_V rfl) ⟨p1_a (-1, 4), by rw [← p1_f]; rfl⟩ h), mt
  (p1_Z x).mpr (c p1_Y ⟨p1_a (3, 0), p1_al⟩ h)⟩, fun ⟨t, s⟩ d a b => by_contra fun U => ?_⟩
 rcases p1_a2 (fun h => by rcases b with ⟨_, e⟩; simp [h, p1_0, conductor7, eisensteinMul] at e)
  (mt (p1_G d).mpr U) with ⟨p, P, g⟩
 have l := dvd_trans g ((p1_o _ _).mp a); exact (P.dvd_or_dvd (p1_al ▸ dvd_trans g ((p1_o _ _).mp
  b))).elim
  (fun r => s ((p1_Z x).mp (dvd_trans (P.associated_of_dvd p1_Y r).symm.dvd l)))
  fun r => t ((p1_H x).mp (dvd_trans (p1_aA P r).dvd l))
private def p1_u (z : p1_h) : Prop := z = 1 ∨ z = p1_a (0, 1) ∨ z = p1_a (-1, -1)
private theorem p1_P {z} (h : p1_u z) : z ^ 3 = 1 := by
 rcases h with rfl | rfl | rfl; · exact one_pow 3
 all_goals rw [← p1_w, pow_succ, sq, ← p1_f, ← p1_f]; rfl
private theorem p1_aB {z w} (Z : p1_u z) (W : p1_u w) : p1_u (z * w) := by
 rcases Z with rfl | rfl | rfl <;> rcases W with rfl | rfl | rfl <;>
  simp only [p1_u, ← p1_f, ← p1_w] <;>
  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
private theorem p1_Q {z} (h : p1_u z) : p1_g z = z ^ 2 ∧ z * p1_g z = 1 ∧ p1_u (p1_g z) := by
 have e : p1_g z = z ^ 2 := by
  rcases h with rfl | rfl | rfl <;> first | simp | (rw [← p1_x, sq, ← p1_f]; rfl)
 exact ⟨e, by rw [e, ← pow_succ', p1_P h], e ▸ sq z ▸ p1_aB h h⟩
private theorem p1_aS {z} (h : p1_u z) (n : ℕ) : z ^ n = z ^ (n % 3) := by
 conv_lhs => rw [← Nat.mod_add_div n 3]; rw [pow_add, pow_mul, p1_P h, one_pow, mul_one]
private theorem p1_as {K : Type*} [CommRing K] [NoZeroDivisors K] (f : p1_h →+* K) (t : f (p1_a (1,
 -1)) ≠ 0) {z w} (Z : p1_u z) (W : p1_u w) (h : f z = f w) : z = w := by
 by_contra n; refine t (mul_self_eq_zero.mp ?_); rw [← sq, ← map_pow]
 simpa [h] using congrArg f (show p1_a (1, -1) ^ 2 = p1_a (0, 1) * (z * w) ^ 2 * (z - w) ^ 2 by
  rcases Z with rfl | rfl | rfl <;> rcases W with rfl | rfl | rfl <;>
   first | exact (n rfl).elim | (simp only [← p1_w, sq, ← p1_W, ← p1_f]; rfl))
private theorem p1_aC {u v} (h : u % 7 = v % 7) : p1_l u = p1_l v := by
 dsimp [p1_l, eps7Int]; rw [h]
private theorem p1_at {u} (h : u % 7 ≠ 0) : p1_u (p1_a (p1_l u)) := by
 dsimp [p1_l, eps7Int]; rw [if_neg h]; split_ifs
 · exact Or.inl p1_w
 · exact Or.inr (Or.inr rfl)
 · exact Or.inr (Or.inl rfl)
private theorem p1_a5 (x) : p1_a p1_k ∣ p1_a x ^ 2 - p1_g (p1_a (p1_l (x.1 + 2 * x.2))) := by
 let u := x.1 + 2 * x.2; rw [show p1_a x ^ 2 - _ = (p1_a x ^ 2 - u ^ 2) + (u ^ 2 - p1_g (p1_a (p1_l
  u))) by ring1]; refine dvd_add (dvd_trans (by
  rw [← p1_t, ← p1_W, p1_Z]; dsimp [u, p1_L, eisensteinSub]; omega) (sub_dvd_pow_sub_pow _ _ 2)) ?_
 rw [← p1_x, show (u : p1_h) ^ 2 = p1_a (u ^ 2, 0) by
  rw [p1_t, Int.cast_pow], ← p1_W, p1_Z, p1_aC (Int.emod_emod u 7).symm]; set r := u % 7
 have s : r ^ 2 % 7 = u ^ 2 % 7 := (Int.mod_modEq u 7).pow 2; rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r
  = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 by omega) with h | h | h | h | h | h | h <;>
  (rw [h] at s ⊢; dsimp [p1_l, p1_e, p1_L, eps7Int, eisensteinConj, eisensteinSub]; omega)
private noncomputable def p1_R (p) : p1_h →+* p1_h ⧸ Ideal.span {p1_a p} := Ideal.Quotient.mk _
private theorem p1_4 {p a} : p1_R p a = 0 ↔ p1_a p ∣ a := Ideal.Quotient.eq_zero_iff_mem.trans
 Ideal.mem_span_singleton
private theorem p1_am {p} (P : Prime (p1_a p)) {Q : Prop} (H : ∀ {K : Type} [Field K] (f : p1_h →+*
 K), Function.Surjective f → (∀ {a}, f a = 0 ↔ p1_a p ∣ a) → Q) : Q := @H _ (IsField.toField ⟨⟨0, 1,
 fun e => P.not_isUnit (isUnit_of_dvd_one (p1_4.mp e.symm))⟩, mul_comm, fun {a} =>
 Quotient.inductionOn' a fun x h => let ⟨_, v, e⟩ := p1_ay P.irreducible (p1_r x ▸ mt p1_4.mpr h)
   ⟨p1_R p v, by
    change p1_R p x * p1_R p v = 1;
    simpa [p1_r, mul_comm, p1_4.mpr (dvd_refl (p1_a p))] using congrArg (p1_R p) e⟩⟩)
  (p1_R p) Quotient.mk''_surjective fun {_} => p1_4
private theorem p1_aD (a b) : p1_l (a * b) = p1_b (p1_l a) (p1_l b) := by
 by_cases E : (a * b) % 7 = 0
 · have z {u : ℤ} (g : 7 ∣ u.natAbs) : p1_l u = (0, 0) := if_pos (Int.emod_eq_zero_of_dvd
    (Int.natCast_dvd.mpr g))
   rw [show p1_l (a * b) = (0, 0) from if_pos E]; rcases p1_M.dvd_mul.mp (Int.natAbs_mul a b ▸
    Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero E)) with g | g <;> simp [z g, p1_b, eisensteinMul]
 · exact p1_am p1_Y fun f _ o => by
    have s (u : ℤ) : f (p1_g (p1_a (p1_l u))) = u ^ 2 := (sub_eq_zero.mp (by
     simpa [p1_t] using o.mpr (p1_a5 (u, 0)))).symm; apply p1_p; rw [p1_f, ← p1_1 (p1_a (p1_l _)), ←
     p1_1 (p1_a _ * _)]; exact congrArg p1_g (p1_as f (mt o.mp (by rw [p1_Z]; omega)) (p1_Q (p1_at
     E)).2.2 (p1_Q (p1_aB (p1_at fun h => E (by rw [Int.mul_emod, h, zero_mul]; rfl)) (p1_at fun h
     => E (by rw [Int.mul_emod, h, mul_zero]; rfl)))).2.2 (by
     simp only [map_mul, s, Int.cast_mul]; ring1))
private theorem p1_5 (u : ℤ) : Int.gcd u 189 = 1 ↔ u % 3 ≠ 0 ∧ u % 7 ≠ 0 := by
 change Nat.Coprime u.natAbs (3 ^ 3 * 7) ↔ _; rw [Nat.coprime_mul_iff_right,
  Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, p1_V.coprime_iff_not_dvd, Nat.coprime_comm
  (m := 7), p1_M.coprime_iff_not_dvd, ← Int.natCast_dvd, ← Int.natCast_dvd]
 simp only [Int.dvd_iff_emod_eq_zero]; rfl
private def p1_m (x : ℤ × ℤ) : Prop := x.1 % 3 = 1 ∧ x.2 % 3 = 0
private theorem p1_aE {x y} (X : p1_m x) (Y : p1_m y) : p1_m (p1_b x y) := by
 have : (x.1 * y.1) % 3 = 1 ∧ (x.2 * y.2) % 3 = 0 ∧ (x.1 * y.2) % 3 = 0 ∧ (x.2 * y.1) % 3 = 0 := by
  simp [Int.mul_emod, X.1, X.2, Y.1, Y.2]
 dsimp [p1_m, p1_b, eisensteinMul]; omega
private theorem p1_aT {x} (h : p1_m x) : p1_m (p1_e x) := by
 rcases h with ⟨_, _⟩; dsimp [p1_m, p1_e, eisensteinConj]; omega
private theorem p1_2 {u x} (U : p1_c u = 1) (X : p1_m x) (h : p1_m (p1_b u x)) : u = (1, 0) := by
 rcases X, h with ⟨⟨_, _⟩, c, d⟩; rcases (p1_ax u).mp U with rfl | rfl | rfl | rfl | rfl | rfl <;>
  (dsimp [p1_b, eisensteinMul] at c d; first | rfl | omega)
private theorem p1_A (x) : p1_b (1, 0) x = x := p1_p (by simp [p1_f, p1_w])
private theorem p1_ae {x} (t : (x.1 + x.2) % 3 ≠ 0) : ∃ u, p1_c u = 1 ∧ p1_m (p1_b u x) := by
 have h1 : x.1 % 3 = 0 ∨ x.1 % 3 = 1 ∨ x.1 % 3 = 2 := by omega
 have h2 : x.2 % 3 = 0 ∨ x.2 % 3 = 1 ∨ x.2 % 3 = 2 := by omega
 have mk (u : ℤ × ℤ) (hu : p1_c u = 1) (hm : p1_m (p1_b u x)) :
   ∃ u, p1_c u = 1 ∧ p1_m (p1_b u x) := ⟨u, hu, hm⟩
 rcases h1 with a | a | a <;> rcases h2 with b | b | b
 · exact absurd (by omega) t
 · exact mk (-1, -1) rfl (by dsimp [p1_m, p1_b, eisensteinMul]; omega)
 · exact mk (1, 1) rfl (by dsimp [p1_m, p1_b, eisensteinMul]; omega)
 · exact mk (1, 0) rfl (by dsimp [p1_m, p1_b, eisensteinMul]; omega)
 · exact mk (0, -1) rfl (by dsimp [p1_m, p1_b, eisensteinMul]; omega)
 · exact absurd (by omega) t
 · exact mk (-1, 0) rfl (by dsimp [p1_m, p1_b, eisensteinMul]; omega)
 · exact absurd (by omega) t
 · exact mk (0, 1) rfl (by dsimp [p1_m, p1_b, eisensteinMul]; omega)
private theorem p1_6 {x u} (U : p1_c u = 1) (Y : p1_m (p1_b u x)) : p1_j x = p1_b (p1_l ((p1_b u
 x).1 + 2 * (p1_b u x).2)) (p1_b u x) := by
 have t : (x.1 + x.2) % 3 ≠ 0 := fun h => by
  have := (p1_H _).mp (p1_f u x ▸ dvd_mul_of_dvd_right ((p1_H x).mpr h) _); have := Y.1
  have := Y.2; omega
 by_cases s : (x.1 + 2 * x.2) % 7 = 0
 · rw [show p1_j x = (0, 0) from if_pos (Or.inr s), show p1_l _ = (0, 0) from if_pos ((p1_Z _).mp
    (p1_f u x ▸ dvd_mul_of_dvd_right ((p1_Z x).mpr s) _))]
   simp [p1_b, eisensteinMul]
 · have m v {y c} (N : p1_c v = 1) (P : p1_m y) (e : y = p1_b v x) (C : c = y.1 + 2 * y.2) :
     eisensteinMul (eps7Int c) y = p1_b (p1_l ((p1_b u x).1 + 2 * (p1_b u x).2)) (p1_b u x) := by
    have i := mul_comm (p1_a v) _ ▸ p1_3 N; have w := p1_2 (u := p1_b u (p1_e v)) (by
     rw [p1_D, p1_z, U, N, mul_one]) (e ▸ P)
     (by rwa [show p1_b (p1_b u (p1_e v)) (p1_b v x) = p1_b u x from p1_p (by
      simp only [p1_f, p1_x]; linear_combination p1_a u * p1_a x * i)])
    have : v = u := p1_p (by
     rw [← mul_one (p1_a u), ← i, ← mul_assoc, ← p1_x, ← p1_f, w, p1_w, one_mul])
    subst C e this; rfl
   have q {y v} (a : y.1 = v.1 * x.1 - v.2 * x.2) (b : y.2 = v.1 * x.2 + v.2 * x.1 - v.2 * x.2) :
     y = p1_b v x := Prod.ext a (by dsimp [p1_b, eisensteinMul]; omega)
   dsimp only [p1_j, heckeChar7Int]; rw [if_neg fun h => h.elim t s]; split_ifs with a b c d e
   · exact m (1, 0) rfl a (p1_A x).symm rfl
   · exact m (-1, 0) rfl b (q (by omega) (by omega)) (by omega)
   · exact m (0, 1) rfl c (q (by omega) (by omega)) (by omega)
   · exact m (0, -1) rfl d (q (by omega) (by omega)) (by omega)
   · exact m (-1, -1) rfl e (q (by omega) (by omega)) (by omega)
   · rcases (show u = (1, 1) by
      rcases (p1_ax u).mp U with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (a (by rwa [p1_A] at Y)).elim
      · exact (b (by dsimp [p1_m, p1_b, eisensteinMul] at Y; exact ⟨by omega, by omega⟩)).elim
      · exact (c (by dsimp [p1_m, p1_b, eisensteinMul] at Y; exact ⟨by omega, by omega⟩)).elim
      · exact (d (by dsimp [p1_m, p1_b, eisensteinMul] at Y; exact ⟨by omega, by omega⟩)).elim
      · rfl
      · exact (e (by dsimp [p1_m, p1_b, eisensteinMul] at Y; exact ⟨by omega, by omega⟩)).elim)
      with rfl
     exact m (1, 1) rfl (by dsimp [p1_m, p1_b, eisensteinMul] at Y ⊢; omega)
      (q (by omega) (by omega)) (by omega)
private theorem p1_a6 {u} (U : p1_c u = 1) (x) : p1_j (p1_b u x) = p1_j x := by
 by_cases h : (x.1 + x.2) % 3 = 0
 · exact (if_pos (Or.inl ((p1_H _).mp (p1_f u x ▸ dvd_mul_of_dvd_right ((p1_H x).mpr h) _)))).trans
    (if_pos (Or.inl h)).symm
 · rcases p1_ae h with ⟨v, V, P⟩
   have e : p1_b (p1_b v (p1_e u)) (p1_b u x) = p1_b v x := p1_p (by
    simp only [p1_f, p1_x]; linear_combination p1_a v * p1_a x * p1_3 U)
   rw [p1_6 (by rw [p1_D, p1_z, V, U, mul_one]) (e.symm ▸ P), e, p1_6 V P]
private theorem p1_aU (x y) : p1_j (p1_b x y) = p1_b (p1_j x) (p1_j y) := by
 by_cases h : (x.1 + x.2) % 3 = 0 ∨ (y.1 + y.2) % 3 = 0
 · have z {a : ℤ × ℤ} (g : (a.1 + a.2) % 3 = 0) (b) : p1_j a = (0, 0) ∧ p1_j (p1_b a b) = (0, 0) :=
    ⟨by dsimp [p1_j, heckeChar7Int]; exact if_pos (Or.inl g), by
    dsimp [p1_j, heckeChar7Int]; exact if_pos (Or.inl ((p1_H _).mp (p1_f a b ▸ dvd_mul_of_dvd_left
     ((p1_H a).mpr g) _)))⟩
   have s : p1_b x y = p1_b y x := p1_p (by simp [p1_f, mul_comm]); rcases h with h | h <;>
    [rw [(z h y).1, (z h y).2]; rw [s, (z h x).1, (z h x).2]] <;> simp [p1_b, eisensteinMul]
 · rcases p1_ae (mt Or.inl h) with ⟨u, U, P⟩; rcases p1_ae (mt Or.inr h) with ⟨v, V, Q⟩
   set a := p1_b u x; set b := p1_b v y; have e : p1_b (p1_b u v) (p1_b x y) = p1_b a b := p1_p (by
    simp only [a, b, p1_f]; ring1)
   rw [p1_6 (by rw [p1_D, U, V, one_mul]) (e.symm ▸ p1_aE P Q), e, p1_6 U P, p1_6 V Q, p1_aC ((show
    (p1_b a b).1 + 2 * (p1_b a b).2 = (a.1 + 2 * a.2) * (b.1 + 2 * b.2) + -(a.2 * b.2) * 7 by
    dsimp [p1_b, eisensteinMul]; ring1) ▸ Int.add_mul_emod_self_right _ _ 7), p1_aD]; exact p1_p (by
    simp only [a, b, p1_f]; ring1)
private theorem p1_aF {x y} (h : Associated (p1_a x) (p1_a y)) : p1_c x = p1_c y := Int.dvd_antisymm
 (p1_O x) (p1_O y) (p1_F h.dvd) (p1_F h.symm.dvd)
private theorem p1_aG (x) : p1_a x = x.1 + x.2 * p1_a (0, 1) := Subtype.ext (by
 simp [p1_a, p1_i, eisensteinToComplex])
private theorem p1_aH {p} {K : Type*} [CommRing K] {q : ℕ} (Q : Nat.Prime q) (P : Prime (p1_a p)) (f
 : p1_h →+* K) (o : ∀ {a}, f a = 0 ↔ p1_a p ∣ a) (d : p1_a p ∣ q) : CharP K q := ⟨fun n => ⟨fun h =>
 by_contra fun c => P.not_isUnit (isUnit_of_dvd_one (by
   have z := congrArg (Int.cast : ℤ → p1_h) (Nat.gcd_eq_gcd_ab q n); rw [(Q.coprime_iff_not_dvd.mpr
    c).gcd_eq_one] at z; push_cast at z
   exact z ▸ dvd_add (dvd_mul_of_dvd_left d _) (dvd_mul_of_dvd_left (o.mp (by rwa [map_natCast]))
    _))),
  fun ⟨k, e⟩ => by simpa [e, Nat.cast_mul] using o.mpr (dvd_mul_of_dvd_left d (k : p1_h))⟩⟩
open Fintype in
private theorem p1_aV {b} (P : Prime (p1_a b)) (t : ¬ p1_a b ∣ p1_a (1, -1)) {R : Prop} (H : ∀ {K :
 Type} {p : ℕ} [Field K] [Fintype K] [DecidableEq K] [NeZero p] [Fact p.Prime] [CharP K p] (f : p1_h
 →+* K), Function.Surjective f → (∀ {a}, f a = 0 ↔ p1_a b ∣ a) → Nat.Prime p → p ≠ 3 → ∀ r : K →+
 ZMod p, Function.Surjective r → card K = (p1_c b).toNat → card K % 3 = 1 → R) : R := p1_am P fun
 {K} _ f s o => by
  have F {q : ℕ} {A : Type} [NeZero q] [Fact q.Prime] [CharP K q] [Fintype A] [DecidableEq A]
    [AddCommGroup A] (Q : Nat.Prime q) (e : A ≃+ K) (r : A →+ ZMod q) (u : Function.Surjective r)
    (c : card A = (p1_c b).toNat) (m : card A % 3 = 1) : R :=
   let d := @ofEquiv_card A K _ e.toEquiv
   @H K q _ (ofEquiv A e.toEquiv) e.symm.toEquiv.decidableEq _ _ _ f s o Q
    (fun h => t (p1_aA P (by
     subst h; simpa [p1_t] using o.mp (show f 3 = 0 by
      rw [map_ofNat]; exact CharP.cast_eq_zero K 3))).symm.dvd)
    (r.comp e.symm.toAddMonoidHom) (u.comp e.symm.surjective) (d.trans c) (d.symm ▸ m)
  rcases (p1_aR P).resolve_left (t ·.symm.dvd) with ⟨q, Q, m, n⟩ | ⟨q, Q, m, a⟩
  · exact p1_ak Q (p1_aH Q P f o ⟨p1_g (p1_a b), by rw [p1_N, n, Int.cast_natCast]⟩) fun _ => by
     let j := ZMod.castHom dvd_rfl K
     have i : Function.Injective j := fun _ _ e => by_contra fun d =>
      let ⟨_, v⟩ := p1_aQ Q (sub_ne_zero.mpr d)
      one_ne_zero (α := K) (by simpa [sub_eq_zero.mpr e] using congrArg j v.symm)
     have z : (b.2 : ZMod q) ≠ 0 := fun e => by
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd b.2 q).mp e with ⟨k, h⟩
      have d : (q : ℤ) ∣ b.1 ^ 2 := ⟨1 + b.1 * k - q * k ^ 2, by
       change b.1 ^ 2 - b.1 * b.2 + b.2 ^ 2 = q at n; rw [h] at n; linear_combination n⟩
      have := Int.le_of_dvd (by have := Q.pos; omega) (n ▸ p1_F ((p1_ad q b).mpr
       ⟨Int.natCast_dvd.mpr (Q.dvd_of_dvd_pow (Int.natAbs_pow b.1 2 ▸ Int.natCast_dvd.mp d)), k,
       h⟩))
      rw [p1_K, sq] at this; have hq : (2 : ℤ) ≤ q := by exact_mod_cast Q.two_le
      have := mul_le_mul_of_nonneg_right hq (by omega : (0 : ℤ) ≤ q); omega
     rcases p1_aQ Q z with ⟨v, V⟩; let w : ZMod q := -b.1 * v; have W : f (p1_a (0, 1)) = j w := by
      rw [map_mul, map_neg]; linear_combination j v * (by simpa [p1_aG b] using o.mpr dvd_rfl :
       j b.1 + j b.2 * f (p1_a (0, 1)) = 0) - f (p1_a (0, 1)) * (by simpa using congrArg j V :
       j b.2 * j v = 1)
     exact F Q (AddEquiv.ofBijective j.toAddMonoidHom ⟨i, fun y => let ⟨x, h⟩ := s y
       let u := p1_n x; ⟨u.1 + u.2 * w, by
        change j _ = y; rw [← h, ← p1_r x, show p1_n x = u from rfl, p1_aG]; simp [W]⟩⟩)
      (AddMonoidHom.id _) Function.surjective_id (by rw [ZMod.card, n, Int.toNat_natCast])
      (by rwa [ZMod.card])
  · exact p1_ak Q (p1_aH Q P f o (by simpa [p1_t] using a.symm.dvd)) fun _ => by
     let j := ZMod.castHom dvd_rfl K; let g : ZMod q × ZMod q →+ K := ⟨⟨fun p => j p.1 + j p.2 * f
      (p1_a (0, 1)), by simp⟩, fun _ _ => by simp; ring1⟩
     refine F (A := ZMod q × ZMod q) Q (AddEquiv.ofBijective g ⟨fun x y e => sub_eq_zero.mp (by
       rcases (p1_ad q ((x - y).1.val, (x - y).2.val)).mp (dvd_trans a.dvd (o.mp (by
        rw [p1_aG, map_add, map_mul, map_intCast, map_intCast]; dsimp only; rw [Int.cast_natCast,
         Int.cast_natCast, ← map_natCast j, ← map_natCast j, ZMod.natCast_zmod_val,
         ZMod.natCast_zmod_val]
        exact (g.map_sub x y).trans (by simp [e])))) with ⟨c, d⟩
       have z (r : ZMod q) (h : (q : ℤ) ∣ r.val) : r = 0 := by
        rw [← r.natCast_zmod_val, ZMod.natCast_eq_zero_iff]; exact Int.natCast_dvd_natCast.mp h
       exact Prod.ext (z _ c) (z _ d)),
      fun y => let ⟨x, h⟩ := s y; let u := p1_n x; ⟨(u.1, u.2), by
       change j u.1 + j u.2 * _ = y; rw [← h, ← p1_r x, show p1_n x = u from rfl, p1_aG u, map_add,
        map_mul, map_intCast, map_intCast, map_intCast, map_intCast]⟩⟩)
      (AddMonoidHom.fst _ _) (fun r => ⟨(r, 0), rfl⟩)
      (by rw [card_prod, ZMod.card, ← p1_aF a, p1_K, ← sq, ← Nat.cast_pow, Int.toNat_natCast])
      (by rw [card_prod, ZMod.card, Nat.mul_mod, m])
private theorem p1_a7 {K : Type*} [CommRing K] (f : p1_h →+* K) (z : K) : z ^ 3 - 1 = (z - 1) * (z -
 f (p1_a (0, 1))) * (z - f (p1_a (-1, -1))) := by
 have s : f (p1_a (0, 1)) + f (p1_a (-1, -1)) = -1 := by
  rw [← map_add, ← p1_aj, show p1_ab (0, 1) (-1, -1) = -(1, 0) from rfl, p1_aw, p1_w]; simp
 have p : f (p1_a (0, 1)) * f (p1_a (-1, -1)) = 1 := by
  rw [← map_mul, ← p1_f, ← map_one f, ← p1_w]; rfl
 linear_combination (z ^ 2 - z) * s + (1 - z) * p
private noncomputable def p1_d {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : p1_h →+* K) (x
 : K) : p1_h :=
 let m := (Fintype.card K - 1) / 3
 if x = 0 then 0 else if x ^ m = 1 then 1
  else if x ^ m = f (p1_a (0, 1)) then p1_a (0, 1) else p1_a (-1, -1)
private theorem p1_I {K : Type*} [Field K] [Fintype K] [DecidableEq K] {f : p1_h →+* K} {x : K} (X :
 x ≠ 0) : p1_u (p1_d f x) := by
 dsimp [p1_d]; rw [if_neg X]; split_ifs; · exact Or.inl rfl
 · exact Or.inr (Or.inl rfl)
 · exact Or.inr (Or.inr rfl)
open Fintype in
private theorem p1_af {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : p1_h →+* K) (M : card K
 % 3 = 1) (x : K) : f (p1_d f x) = x ^ ((card K - 1) / 3) := by
 have := one_lt_card (α := K); dsimp [p1_d]; split_ifs with h a b
 · rw [h, map_zero, zero_pow (by omega)]
 · exact (map_one f).trans a.symm
 · exact b.symm
 · have z := p1_a7 f (x ^ ((card K - 1) / 3))
   rw [← pow_mul, show (card K - 1) / 3 * 3 = card K - 1 by omega, show x ^ (card K - 1) = 1 by
    simpa [card_units] using congrArg Units.val (pow_card_eq_one (x := Units.mk0 x h)), sub_self]
    at z; exact (sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_left (mul_ne_zero (sub_ne_zero.mpr
    a) (sub_ne_zero.mpr b)))).symm
private theorem p1_S {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : p1_h →+* K) (t : f (p1_a
 (1, -1)) ≠ 0) (M : Fintype.card K % 3 = 1) (x y) : p1_d f (x * y) = p1_d f x * p1_d f y := by
 by_cases h : x = 0 ∨ y = 0; · rcases h with rfl | rfl <;> simp [p1_d]
 · have a := mt Or.inl h; have b := mt Or.inr h
   exact p1_as f t (p1_I (mul_ne_zero a b)) (p1_aB (p1_I a) (p1_I b))
    (by simp [p1_af f M, mul_pow])
open Polynomial in
private noncomputable def p1_an (R : Type*) [CommRing R] (q : ℕ) : Ideal R[X] := Ideal.span {∑ i ∈
 Finset.range q, X ^ i}
open Polynomial in
private noncomputable def p1_B {R : Type*} [CommRing R] (q : ℕ) : R →+* R[X] ⧸ p1_an R q :=
 (Ideal.Quotient.mk _).comp C
open Polynomial in
private noncomputable def p1_T {R : Type*} [CommRing R] (q : ℕ) : R[X] ⧸ p1_an R q :=
 Ideal.Quotient.mk _ X
open Polynomial in
private theorem p1_au {R : Type*} [CommRing R] [Nontrivial R] {q : ℕ} (Q : 2 ≤ q) :
 Function.Injective (p1_B (R := R) q) := fun a b e => sub_eq_zero.mp (by
 by_contra c; rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (show p1_B q (a
  - b) = 0 by simp [e])) with ⟨B, h⟩
 have d := congrArg natDegree (show (X ^ q - C 1 : R[X]) * B = C (a - b) * (X - C 1) by
  simp only [map_one, ← geom_sum_mul, ← mul_right_comm, ← h])
 rw [(monic_X_pow_sub_C (1 : R) (by omega)).natDegree_mul' fun z => c (by
  simpa [z] using congrArg (·.coeff 0) h), natDegree_X_pow_sub_C] at d; have := (natDegree_mul_le (p
  := C (a - b)) (q := X - C 1)).trans
  (by rw [natDegree_C, zero_add, natDegree_X_sub_C])
 omega)
open Polynomial in
private theorem p1_a8 {R : Type*} [CommRing R] {q : ℕ} (a : ℕ) : p1_T (R := R) q ^ a = p1_T q ^ (a %
 q) := sub_eq_zero.mp (by
 dsimp [p1_T]; rw [← map_pow, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, p1_an,
  Ideal.mem_span_singleton, show (X : R[X]) ^ a - X ^ (a % q) = X ^ (a % q) * ((X ^ q) ^ (a / q) - 1
  ^ (a / q)) by
   conv_lhs => arg 1; rw [← Nat.mod_add_div a q]
   simp [pow_add, pow_mul, mul_sub]]
 exact dvd_mul_of_dvd_right (dvd_trans ⟨X - 1, (geom_sum_mul X q).symm⟩ (sub_dvd_pow_sub_pow _ _ _))
  _)
open Finset in
private theorem p1_a9 {K R : Type*} [AddCommGroup K] [Fintype K] [CommRing R] {p : ℕ} [NeZero p] (t
 : K →+ ZMod p) (s : Function.Surjective t) : ∑ x, p1_T (R := R) p ^ (t x).val = 0 := by
 rw [← sum_fiberwise_of_maps_to (g := t) fun _ _ => mem_univ _, sum_congr rfl fun a _ => show _ =
  ((univ.filter (t · = 0)).card : Polynomial R ⧸ _) * p1_T p ^ a.val by
    rcases s a with ⟨y, rfl⟩; rw [sum_congr rfl fun _ h => by
     rw [(mem_filter.mp h).2], sum_const, nsmul_eq_mul, show (univ.filter (t · = t y)).card =
      (univ.filter (t · = 0)).card from card_nbij' (· - y) (· + y) (fun _ h => by
      simpa [sub_eq_zero] using (mem_filter.mp h).2)
      (fun _ h => by simp [(mem_filter.mp h).2]) (fun _ _ => by simp) fun _ _ => by simp],
  ← mul_sum, sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt)
   (fun _ _ _ _ e => ZMod.val_injective p e)
   (fun i h => ⟨i, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp h)⟩) fun _ _ => rfl]
 dsimp [p1_T]; simp only [← map_pow, ← map_sum]; rw [show Ideal.Quotient.mk (p1_an R p) _ = 0 from
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), mul_zero]
private theorem p1_7 {K R : Type*} [Field K] [Fintype K] [AddCommMonoid R] {u : K} (U : u ≠ 0) (g :
 K → R) : ∑ x, g (u * x) = ∑ x, g x := Equiv.sum_comp (Equiv.mulLeft₀ u U) g
open Polynomial in
private noncomputable def p1_s {K R : Type*} [Field K] [Fintype K] [DecidableEq K] [CommRing R] {p :
 ℕ} (g : p1_h →+* R) (f : p1_h →+* K) (t : K →+ ZMod p) : R[X] ⧸ p1_an R p := ∑ x, p1_B p (g (p1_d f
 x)) * p1_T p ^ (t x).val
open Finset in
private theorem p1_aI {K R : Type*} [Field K] [Fintype K] [DecidableEq K] [CommRing R] {p : ℕ}
 [NeZero p] (g : p1_h →+* R) (f : p1_h →+* K) (r : f (p1_a (1, -1)) ≠ 0) (M : Fintype.card K % 3 =
 1) (t : K →+ ZMod p) (s : Function.Surjective t) : p1_s g f t * p1_s (g.comp p1_g) f t = p1_B p (g
 (Fintype.card K)) ∧ p1_s g f t * p1_s g f t = p1_B p (g (∑ x, p1_d f x * p1_d f (x + 1))) * p1_s
 (g.comp p1_g) f t ∧ p1_s g f t ^ 3 = p1_B p (g ((∑ x, p1_d f x * p1_d f (x + 1)) * Fintype.card K))
 := by
 let z x := p1_T (R := R) p ^ (t x).val; let c a := p1_B p (g a); have N : p1_d f (-1) = 1 := by
  conv_lhs => rw [show (-1 : K) = -1 * (-1 * -1) by ring1]
  rw [p1_S f r M, p1_S f r M, ← sq, ← pow_succ', p1_P (p1_I (neg_ne_zero.mpr one_ne_zero))]
 have S : ∑ x, p1_d f x = 0 := by
  rcases p1_az (K := K) (by rw [Nat.card_eq_fintype_card, Fintype.card_units]) with ⟨u, _, n, _⟩
  have := Fintype.one_lt_card (α := K); have e := p1_7 u.ne_zero (p1_d f); simp only [p1_S f r M, ←
   mul_sum] at e; exact (mul_eq_zero.mp (show (p1_d f u - 1) * _ = 0 by
   linear_combination e)).resolve_left
   (sub_ne_zero.mpr fun h => n (k := (Fintype.card K - 1) / 3) (by omega) (by omega) (by
    simpa [h] using (p1_af f M u).symm))
 have P (k : p1_h →+* p1_h) : p1_s g f t * p1_s (g.comp k) f t = ∑ x, c (p1_d f x) * ∑ y, c (p1_d f
  y * k (p1_d f y)) * z ((x + 1) * y) := by
  dsimp only [p1_s, RingHom.coe_comp, Function.comp_apply]
  rw [mul_sum, sum_congr rfl fun y _ => show _ * _ = ∑ x, c (p1_d f x) * (c (p1_d f y * k (p1_d f
   y)) * z ((x + 1) * y)) by
    by_cases Y : y = 0; · simp [Y, p1_d, c]
    · rw [sum_mul, ← p1_7 Y fun x => c (p1_d f x) * z x * (c (k (p1_d f y)) * z y)]
      exact sum_congr rfl fun x _ => by
       have e : z (y * x) * z y = z ((x + 1) * y) := by
        dsimp [z]; rw [← pow_add, p1_a8, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val,
         ZMod.natCast_zmod_val, ← map_add, show y * x + y = (x + 1) * y by ring1]
       simp only [c, p1_S f r M, map_mul]; linear_combination c (p1_d f x) * c (p1_d f y) * c (k
        (p1_d f y)) * e,
   sum_comm]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
 have T {x : K} (h : x ∈ univ.erase (-1)) : x + 1 ≠ 0 := fun e => (mem_erase.mp h).1 (by
  linear_combination e); have Z : z 0 = 1 := by simp [z]
 have U (F : K → _) : ∑ y, c (p1_d f y * p1_g (p1_d f y)) * F y = ∑ y ∈ univ.erase 0, F y := by
  rw [← add_sum_erase _ _ (mem_univ 0), show p1_d f 0 = 0 from if_pos rfl]; simp only [c, zero_mul,
   map_zero, zero_add]; exact sum_congr rfl fun _ h => by
   simp [(p1_Q (p1_I (mem_erase.mp h).1)).2.1]
 have A : p1_s g f t * p1_s (g.comp p1_g) f t = c (Fintype.card K) := by
  rw [P p1_g, ← add_sum_erase _ _ (mem_univ (-1)), neg_add_cancel, N]; dsimp only [c]; rw [map_one,
   map_one, one_mul, U]; simp only [zero_mul, Z, sum_const, card_erase_of_mem (mem_univ (0 : K)),
   card_univ, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl fun x h => show c (p1_d f x) * _ = -c (p1_d f x) by
    rw [U]; have e := p1_7 (T h) z
    rw [← add_sum_erase _ _ (mem_univ 0), p1_a9 t s, mul_zero, Z] at e
    linear_combination c (p1_d f x) * e, sum_neg_distrib]
  dsimp only [c]; rw [← map_sum, ← map_sum, show ∑ x ∈ univ.erase (-1 : K), p1_d f x = -1 by
    rw [← add_sum_erase _ _ (mem_univ (-1)), N] at S; linear_combination S,
   map_neg, map_one, map_neg, map_one, neg_neg, map_natCast, map_natCast,
   Nat.cast_sub Fintype.card_pos, Nat.cast_one, sub_add_cancel]
 have B : p1_s g f t * p1_s g f t = c (∑ x, p1_d f x * p1_d f (x + 1)) * p1_s (g.comp p1_g) f t :=
  by
  have q x : p1_d f x * p1_d f x = p1_g (p1_d f x) := by
   by_cases h : x = 0; · simp [h, p1_d]
   · rw [← sq, (p1_Q (p1_I h)).1]
  have e := P (RingHom.id _); rw [show g.comp (RingHom.id _) = g from rfl] at e
  dsimp only [RingHom.id_apply] at e; rw [e, ← add_sum_erase _ _ (mem_univ (-1)), neg_add_cancel]
  simp only [c, q, zero_mul, Z, mul_one, ← map_sum, S, map_zero, mul_zero, zero_add]
  rw [sum_congr rfl fun x h => show c (p1_d f x) * _ = c (p1_d f x * p1_d f (x + 1)) * p1_s (g.comp
   p1_g) f t by
    simp only [c, map_mul, mul_assoc]; congr 1; rw [p1_s, mul_sum]; dsimp only [RingHom.coe_comp,
     Function.comp_apply]; rw [← p1_7 (T h) fun y => c (p1_d f (x + 1)) * (c (p1_g (p1_d f y)) * z
     y)]; refine sum_congr rfl fun y _ => ?_; dsimp only [c]; rw [p1_S f r M, map_mul, map_mul,
     map_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul g, (p1_Q (p1_I (T h))).2.1, map_one,
     map_one, one_mul],
   ← sum_mul]; simp only [c, ← map_sum]
  rw [← add_sum_erase univ (fun x => p1_d f x * p1_d f (x + 1)) (mem_univ (-1)), neg_add_cancel,
   show p1_d f 0 = 0 from if_pos rfl, mul_zero, zero_add]
 exact ⟨A, B, by rw [pow_succ, sq, B, mul_assoc, mul_comm _ (p1_s g f t), A]; simp [c]⟩
open Polynomial in
private theorem p1_ba {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [CommRing L] [Nontrivial
 L] {q l : ℕ} (Q : Nat.Prime q) (P : Nat.Prime l) [NeZero q] [CharP L l] (g : p1_h →+* L) (f : p1_h
 →+* K) (t : K →+ ZMod q) : p1_s g f t ^ l = ∑ x, p1_B q (g (p1_d f x ^ l)) * p1_T q ^ (t (l *
 x)).val := p1_ak (R := L[X] ⧸ p1_an L q) P ⟨fun n => by
 rw [← map_natCast (p1_B q), ← map_zero (p1_B q), (p1_au Q.two_le).eq_iff, CharP.cast_eq_zero_iff L
  l]⟩ fun _ => by
  rw [p1_s, sum_pow_char]; exact Finset.sum_congr rfl fun x _ => by
   rw [mul_pow, ← map_pow, ← map_pow, ← pow_mul, p1_a8, ← ZMod.val_natCast, Nat.cast_mul,
    ZMod.natCast_zmod_val, mul_comm (t x), ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul]
private theorem p1_av {K : Type*} [AddGroupWithOne K] {q l : ℕ} (Q : Nat.Prime q) [CharP K q] (P :
 Nat.Prime l) (d : l ≠ q) : (l : K) ≠ 0 := fun e => d ((P.dvd_iff_eq Q.ne_one).mp
 ((CharP.cast_eq_zero_iff K q l).mp e))
open Finset in
private theorem p1_bb {b} {K : Type*} {p : ℕ} [Field K] [Fintype K] [DecidableEq K] [NeZero p]
 [CharP K p] (P : Prime (p1_a b)) {h : ¬ p1_a b ∣ p1_a (1, -1)} (r : p1_m b) (f : p1_h →+* K) (o : ∀
 {a}, f a = 0 ↔ p1_a b ∣ a) (Q : Nat.Prime p) (l : p ≠ 3) (t : K →+ ZMod p) (s : Function.Surjective
 t) (c : Fintype.card K = (p1_c b).toNat) (M : Fintype.card K % 3 = 1) : ∑ x, p1_d f x * p1_d f (x +
 1) = -p1_a b := by
 have T := mt o.mp h; set J := ∑ x, p1_d f x * p1_d f (x + 1)
 rcases p1_aI (RingHom.id _) f T M t s with ⟨A, B, _⟩; have C := (p1_aI p1_g f T M t s).2.1
 rw [show p1_g.comp p1_g = RingHom.id _ from RingHom.ext p1_1] at C; rw [show (RingHom.id p1_h).comp
  p1_g = p1_g from rfl] at A B; dsimp only [RingHom.id_apply] at A B C
 have N : p1_c (p1_n J) = p1_c b := (Int.cast_injective (α := p1_h) (by
  rw [← p1_N, p1_r, Int.cast_natCast]
  exact (mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (p1_au Q.two_le (by
   rw [← sq, map_pow, ← A, mul_pow, sq, sq, B, C, map_mul, map_mul, ← A]; ring1)).symm))).trans
  (c ▸ Int.toNat_of_nonneg (p1_O b))
 have D : p1_a b ∣ J := o.mp (by
  rcases p1_az (K := K) (by rw [Nat.card_eq_fintype_card, Fintype.card_units]) with ⟨g, _, n, _⟩
  have := Fintype.one_lt_card (α := K); let m := (Fintype.card K - 1) / 3
  have E (x : K) : x ^ m * (x + 1) ^ m = ∑ j ∈ range (m + 1), Nat.choose m j * x ^ (m + j) := by
   rw [add_pow, mul_sum]; exact sum_congr rfl fun _ _ => by simp [pow_add]; ring1
  simp only [J, map_sum, map_mul, p1_af f M]; simp only [m, E]; rw [sum_comm]
  refine sum_eq_zero fun j y => ?_; have := mem_range.mp y; rw [← mul_sum]
  have e := p1_7 g.ne_zero (· ^ (m + j)); simp only [mul_pow, ← mul_sum] at e
  rw [show ∑ x : K, x ^ (m + j) = 0 from (mul_eq_zero.mp (show ((g : K) ^ (m + j) - 1) * _ = 0 by
   linear_combination e)).resolve_left (sub_ne_zero.mpr (n (by omega) (by omega))), mul_zero])
 have R : p1_m (-p1_n J) := p1_ak (R := p1_h ⧸ Ideal.span {p1_a (3, 0)}) p1_V ⟨fun n => by
   rw [← map_natCast (p1_R _), p1_4, ← Int.cast_natCast, ← p1_t, p1_ad]
   exact (and_iff_left (dvd_zero _)).trans Int.natCast_dvd_natCast⟩ fun _ => by
  let k := p1_R (3, 0)
  have i := p1_au Q.two_le (show p1_B p (k (J * Fintype.card K)) = p1_B p (-1) by
   rw [← (p1_aI k f T M t s).2.2, p1_ba Q p1_V k f t, ← add_sum_erase _ _ (mem_univ (0 : K))]
   have e := p1_7 (p1_av (K := K) Q p1_V l.symm)
    fun x => p1_T (R := p1_h ⧸ Ideal.span {p1_a (3, 0)}) p ^ (t x).val
   rw [p1_a9 t s, ← add_sum_erase _ _ (mem_univ (0 : K))] at e; simp only [mul_zero, map_zero,
    ZMod.val_zero, pow_zero, show p1_d f 0 = 0 from if_pos rfl, zero_pow (by omega : 3 ≠ 0),
    zero_mul, zero_add] at e ⊢
   rw [sum_congr rfl fun _ y => by
    rw [p1_P (p1_I (mem_erase.mp y).1), map_one, map_one, one_mul], map_neg, map_one]
   linear_combination e)
  rw [map_mul, map_natCast, ← Nat.mod_add_div (Fintype.card K) 3, M, Nat.cast_add, Nat.cast_mul,
   CharP.cast_eq_zero _ 3, zero_mul, add_zero, Nat.cast_one, mul_one] at i
  rcases (p1_ad 3 (p1_L (-p1_n J) (1, 0))).mp (p1_4.mp (by
   change k _ = 0; rw [p1_W, p1_aw, p1_r, p1_w, map_sub, map_neg, map_one, i]; ring1))
   with ⟨_, _⟩; dsimp [p1_m, p1_L, eisensteinSub] at *; omega
 rcases p1_ac (x := b) (y := -p1_n J) (fun e => P.ne_zero (e ▸ p1_C))
  (by rw [p1_aw, p1_r]; exact dvd_neg.mpr D)
  (by rw [show p1_c (-p1_n J) = p1_c (p1_n J) by dsimp [p1_c, eisensteinNorm]; ring1, N])
  with ⟨u, U, e⟩
 have := congrArg p1_a (p1_2 U r (e ▸ R) ▸ e); rw [p1_aw, p1_r, p1_f, p1_w, one_mul] at this
 linear_combination -this
private def p1_J (a : ℤ × ℤ) (x z : p1_h) : Prop := p1_u z ∧ p1_a a ∣ x ^ (((p1_c a).toNat - 1) / 3)
 - z
private theorem p1_bc {a b} {q p : ℕ} (A : Prime (p1_a a)) (B : Prime (p1_a b)) (r : p1_m a) (Q :
 Nat.Prime q) (P : Nat.Prime p) (N : p1_c a = q) (M : q % 3 = 1) (D : p1_a b ∣ p) (d : p ≠ q) : ∃ z,
 p1_J a p z ∧ (p % 3 = 1 → p1_a b ∣ (-q * p1_a a) ^ ((p - 1) / 3) - p1_g z) ∧ (p % 3 = 2 → p1_a b ∣
 (-q * p1_a a) ^ ((p + 1) / 3) - z * q) := by
 have T : ¬ p1_a a ∣ p1_a (1, -1) := fun h => by
  have := Int.le_of_dvd (by omega) (show (q : ℤ) ∣ 3 from N ▸ p1_F h); have := Q.two_le; omega
 refine p1_aV A T fun {K k} _ _ _ _ _ _ f _ o I l t s c m => p1_am B fun {L} _ g _ v => p1_ak P
  (p1_aH P B g v D) fun _ => ?_
 have E : Fintype.card K = q := c.trans (N ▸ Int.toNat_natCast q)
 rcases (Q.dvd_iff_eq I.ne_one).mp ((CharP.cast_eq_zero_iff K k q).mp (by
  rw [← map_natCast f]; exact o.mpr ⟨p1_g (p1_a a), by rw [p1_N, N, Int.cast_natCast]⟩)) with rfl
 set z := p1_d f p; have Z := p1_I (f := f) (p1_av Q P d); have y := mt o.mp T
 rcases p1_aI g f y m t s with ⟨u, _, w⟩; rw [p1_bb (h := T) A r f o Q l t s c m, E, neg_mul,
  mul_comm (p1_a a), ← neg_mul] at w; rw [E] at u; set G := p1_s g f t
 have F (h : p1_h →+* p1_h) i (W : ∀ {x}, p1_u x → x ^ p = h x) (U : i * h z = 1) :
   G ^ p = p1_B q (g i) * p1_s (g.comp h) f t := by
  rw [p1_ba Q P g f t, p1_s, Finset.mul_sum]; dsimp only [RingHom.coe_comp, Function.comp_apply]
  rw [← p1_7 (p1_av Q P d) fun x => p1_B q (g i) * (p1_B q (g (h (p1_d f x))) * p1_T q ^ (t
   x).val)]; refine Finset.sum_congr rfl fun x _ => ?_
  have e : p1_d f x ^ p = i * h (p1_d f (p * x)) := by
   by_cases X : x = 0; · simp [X, p1_d, P.ne_zero]
   · rw [W (p1_I X), p1_S f y m, map_mul]; linear_combination h (p1_d f x) * U.symm
  simp only [e, map_mul, ← mul_assoc]
 refine ⟨z, ⟨Z, o.mp (by rw [map_sub, map_pow, map_natCast, p1_af f m, c, sub_self])⟩, fun n => v.mp
  (by
   rw [map_sub, sub_eq_zero]
   exact mul_right_cancel₀ (by simpa using p1_av (K := L) P Q d.symm) (p1_au Q.two_le (by
    have e := F (RingHom.id _) (p1_g z) (fun C => by rw [p1_aS C, n, pow_one]; rfl)
     (mul_comm z _ ▸ (p1_Q Z).2.1)
    rw [show g.comp (RingHom.id _) = g from rfl, show G ^ p = p1_B q (g ((-q * p1_a a) ^ ((p - 1) /
     3))) * G by
     conv_lhs => rw [show p = 3 * ((p - 1) / 3) + 1 by omega]
     rw [pow_add, pow_one, pow_mul, w, ← map_pow, ← map_pow]] at e
    rw [map_mul, map_mul, ← map_natCast g, ← u, ← mul_assoc, e, mul_assoc]))),
  fun n => v.mp (by rw [map_sub, sub_eq_zero]; exact p1_au Q.two_le (by
   have e := F p1_g z (fun C => by rw [p1_aS C, n, (p1_Q C).1]) (p1_Q Z).2.1
   rw [map_mul, map_mul, ← u, mul_comm G, ← mul_assoc, ← e, ← pow_succ, show p + 1 = 3 * ((p + 1) /
    3) by omega, pow_mul, w, ← map_pow, ← map_pow, Nat.mul_div_cancel_left _ (by omega)]))⟩
private theorem p1_bd {p} {K : Type} [CommRing K] (f : p1_h →+* K) (s : Function.Surjective f) (o :
 ∀ {a}, f a = 0 ↔ p1_a p ∣ a) (F : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ) (G : K × K → K) (H : ∀ x y, f (p1_a (F x
 y)) = G (f (p1_a x), f (p1_a y))) : Nat.card { Q : EisensteinRes p × EisensteinRes p // ∃ x y, Q.1
 = Quot.mk _ x ∧ Q.2 = Quot.mk _ y ∧ EisensteinDvd p (F x y) } = Nat.card { P : K × K // G P = 0 }
 := by
 let e := Equiv.ofBijective (Quot.lift (fun x => f (p1_a x)) fun _ _ h => sub_eq_zero.mp (by
  rw [← map_sub, ← p1_W, o]; exact (p1_o _ _).mp h))
  ⟨fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ h => Quot.sound ((p1_o _ _).mpr
   (o.mp (by simp [p1_W, h]))), fun y => let ⟨z, h⟩ := s y; ⟨Quot.mk _ (p1_n z), (congrArg f (p1_r
   z)).trans h⟩⟩
 exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr e e) fun ⟨a, b⟩ => ⟨fun ⟨x, y, X, Y, d⟩
  => by
    dsimp at X Y; subst X Y; exact (H x y).symm.trans (o.mpr ((p1_o _ _).mp d)),
   Quot.inductionOn a fun x => Quot.inductionOn b fun y h => ⟨x, y, rfl, rfl, (p1_o _ _).mpr (o.mp
    ((H x y).trans h))⟩⟩)
private theorem p1_be {p} {K : Type} [CommRing K] (f : p1_h →+* K) (s : Function.Surjective f) (o :
 ∀ {a}, f a = 0 ↔ p1_a p ∣ a) : cmCurveMinimalAffineCount p1_k p = Nat.card { P : K × K // P.2 ^ 2 +
 f (p1_a p1_k) * P.2 - P.1 ^ 3 = 0 } := p1_bd f s o (fun x y => p1_L (p1_ab (p1_b y y) (p1_b p1_k
 y)) (p1_b x (p1_b x x))) _
  fun _ _ => by simp [p1_W, p1_aj, p1_f]; ring1
open Finset in
private theorem p1_bf (p : ℤ × ℤ) (I : IsEisensteinPrime p) (L : ¬ EisensteinDvd p p1_0) :
 ((cmCurveMinimalAffineCount p1_k p : ℤ) : ℂ) = (eisensteinNorm p : ℂ) - (heckeChar7 p + starRingEnd
 ℂ (heckeChar7 p)) := by
 have E := (p1_aZ p).mp I; have h3 : ¬ p1_a p ∣ p1_a (1, -1) := fun d => L ((p1_o _ _).mpr
  (dvd_trans d ⟨p1_a (-1, 4), by rw [← p1_f]; rfl⟩))
 have hv : ¬ p1_a p ∣ p1_a p1_k := fun d => L ((p1_o _ _).mpr (dvd_trans d ⟨p1_a (3, 0), p1_al⟩))
 rcases p1_ae (fun h => h3 ((p1_X p1_V rfl).associated_of_dvd E ((p1_H p).mpr h)).symm.dvd) with ⟨w,
  W, J⟩; let b := p1_b w p; have A : Associated (p1_a p) (p1_a b) := ⟨((p1_G w).mp W).unit, by
  simp [b, p1_f, mul_comm]⟩; have B := A.prime E
 have T : ¬ p1_a b ∣ p1_a (1, -1) := fun h => h3 (dvd_trans A.dvd h)
 have V : ¬ p1_a b ∣ p1_a p1_k := fun h => hv (dvd_trans A.dvd h); have R : p1_J b (p1_a p1_k) (p1_g
  (p1_a (p1_l (b.1 + 2 * b.2)))) := by
  have se {a x z y} (P : Prime (p1_a a)) (t : ¬ p1_a a ∣ p1_a (1, -1)) :
    p1_J a x z → p1_J a x y → z = y := fun ⟨c, d⟩ ⟨g, k⟩ => p1_am P fun f _ o =>
   p1_as f (mt o.mp t) c g (by simpa [sub_eq_zero] using o.mpr (dvd_sub k d))
  have sm {a x y z i} : p1_J a x z → p1_J a y i → p1_J a (x * y) (z * i) := fun ⟨c, d⟩ ⟨g, k⟩ =>
   ⟨p1_aB c g, by
    set m := ((p1_c a).toNat - 1) / 3; rw [mul_pow, show x ^ m * y ^ m - z * i = (x ^ m - z) * y ^ m
     + z * (y ^ m - i) by ring1]
    exact dvd_add (dvd_mul_of_dvd_left d _) (dvd_mul_of_dvd_right k _)⟩
  have sp {a x} (P : Prime (p1_a a)) (t : ¬ p1_a a ∣ p1_a (1, -1)) (h : ¬ p1_a a ∣ p1_a x) :
    ∃ z, p1_J a (p1_a x) z := p1_aV P t fun f _ o _ _ _ _ c M =>
   ⟨p1_d f (f (p1_a _)), p1_I (mt o.mp h), o.mp (by rw [map_sub, map_pow, p1_af f M, c, sub_self])⟩
  have s7 {x} (X : ¬ p1_a p1_k ∣ p1_a x) :
    p1_J p1_k (p1_a x) (p1_g (p1_a (p1_l (x.1 + 2 * x.2)))) :=
   ⟨(p1_Q (p1_at (mt (p1_Z x).mpr X))).2.2, p1_a5 x⟩
  have d3 {a} {r : ℕ} (P : Nat.Prime r) (N : p1_c a = r) (_ : r % 3 = 1)
    (h : p1_a a ∣ p1_a (1, -1)) : False := by
   have := Int.le_of_dvd (by omega) (show (r : ℤ) ∣ 3 from N ▸ p1_F h); have := P.two_le; omega
  have v3 := @d3 p1_k 7 p1_M rfl rfl
  rcases (p1_aR B).resolve_left (T ·.symm.dvd) with ⟨q, Q, m, n⟩ | ⟨q, Q, m, a⟩
  · by_cases g : q = 7
    · subst g; rcases p1_ac (x := b) (fun e => B.ne_zero (e ▸ p1_C)) ((B.dvd_or_dvd (show p1_a b ∣
       p1_a p1_k * p1_a (-2, -3) from ⟨p1_g (p1_a b), by
        rw [← p1_f, show p1_b p1_k (-2, -3) = (7, 0) from rfl, p1_t, p1_N, n]; rfl⟩)
       ).resolve_left V) n with ⟨u, U, e⟩
      rw [p1_2 U J (e ▸ (⟨by omega, by omega⟩ : p1_m (-2, -3))), p1_A] at e; rw [← e, show p1_l (-2
       + 2 * -3) = (1, 0) from rfl, p1_w, map_one]; exact ⟨Or.inl rfl, p1_a (0, -3), by
       rw [← p1_w, show ((p1_c (-2, -3)).toNat - 1) / 3 = 2 from rfl, sq, ← p1_f, ← p1_W, ← p1_f];
       rfl⟩
    · have rh {a i} {r s : ℕ} {c d x y} (P : p1_m a) (F : Nat.Prime r) (G : Nat.Prime s)
        (u : p1_c a = r) (v : p1_c i = s) (f : r % 3 = 1) (k : s % 3 = 1) (l : s ≠ r)
        (C : p1_J i (p1_a a) c) (D : p1_J i (p1_a (p1_e a)) d) (X : p1_J a (p1_a i) x)
        (Y : p1_J a (p1_a (p1_e i)) y) : c ^ 2 * d = (x * y) ^ 2 := by
       have H := p1_X F u; have J := p1_X G v; rcases p1_bc H J P F G u f ⟨p1_g (p1_a i), by
        rw [p1_N, v, Int.cast_natCast]⟩ l with ⟨z, S, o, _⟩; have t := sm (sm (⟨Or.inl rfl, by
        rw [v, Int.toNat_natCast, Even.neg_one_pow ⟨((s - 1) / 3) / 2, by
         have := G.eq_two_or_odd; omega⟩, sub_self]; simp⟩ : p1_J i (-1) 1) (sm C C)) D
       rw [show (-1 : p1_h) * (p1_a a * p1_a a) * p1_a (p1_e a) = -r * p1_a a by
        rw [p1_x, ← Int.cast_natCast, ← u, ← p1_N]; ring1, one_mul, ← sq] at t
       rw [se J (d3 G v k) t ⟨(p1_Q S.1).2.2, by rw [v, Int.toNat_natCast]; exact o k⟩, (p1_Q
        S.1).1, se H (d3 F u f) S (by simpa [p1_x, p1_N, v] using sm X Y)]
      have N : p1_c b ≠ p1_c p1_k := by rw [n]; change (q : ℤ) ≠ 7; omega
      rcases sp B T V with ⟨c, C⟩; have X := s7 fun h => V (p1_Y.associated_of_dvd B h).symm.dvd
      rcases sp B T fun h => N (p1_z p1_k ▸ p1_aF (B.associated_of_dvd (p1_X (p := p1_e p1_k) p1_M
       rfl) h)) with ⟨d, D⟩; rcases sp p1_Y v3 fun h => N (p1_z b ▸ (p1_aF (p1_Y.associated_of_dvd
       (p1_X (p := p1_e b) Q ((p1_z b).trans n)) h)).symm) with ⟨y, Y⟩
      have u := rh ⟨rfl, rfl⟩ p1_M Q rfl n rfl m g C D X Y
      have v := rh J Q p1_M n rfl m rfl (Ne.symm g) X Y C D; set r := p1_g (p1_a (p1_l (b.1 + 2 *
       b.2)))
      rwa [show c = r by
       conv_lhs => rw [← mul_one c, ← p1_P C.1, ← mul_one (c * _), ← p1_P D.1]
       rw [show c * c ^ 3 * d ^ 3 = c ^ 2 * d * (c * d) ^ 2 by
        ring1, u, ← v, show (r * y) ^ 2 * (r ^ 2 * y) = r * r ^ 3 * y ^ 3 by
         ring1, p1_P X.1, p1_P Y.1]
       ring1] at C
  · rcases (Associated.trans ⟨-1, by simp [p1_t]⟩ a : Associated (p1_a (-q, 0)) (p1_a b)) with ⟨u,
     U⟩
    have e : p1_b (p1_n u) (-q, 0) = b := p1_p (by rw [p1_f, p1_r, mul_comm, U]); rw [p1_2 (u :=
     p1_n u) ((p1_G _).mpr (by rw [p1_r]; exact u.isUnit)) (⟨by dsimp; omega, rfl⟩ : p1_m (-(q : ℤ),
     0)) (by rwa [e]), p1_A] at e; rw [← e] at B ⊢; have N : q ≠ 7 := by omega
    set k := (q + 1) / 3; have D : p1_a (-(q : ℤ), 0) ∣ (q : p1_h) := ⟨-1, by simp [p1_t]⟩
    rcases p1_bc p1_Y B ⟨rfl, rfl⟩ p1_M Q rfl rfl D N with ⟨z, S, _, d⟩
    have Z : z = p1_g (p1_a (p1_l (-(q : ℤ) + 2 * 0))) := se p1_Y v3 S (by
     simpa [p1_t, show p1_l (-(q : ℤ)) = p1_l q by
      simpa [show p1_l (-1) = (1, 0) from rfl, p1_A] using p1_aD (-1) q] using
      s7 (x := (q, 0)) fun h => N ((Q.eq_one_or_self_of_dvd 7 (Int.natCast_dvd_natCast.mp
       (Int.dvd_of_emod_eq_zero (by simpa using (p1_Z (q, 0)).mp h)))).resolve_left (by
       omega)).symm)
    refine Z ▸ ⟨S.1, ?_⟩
    rw [p1_K, neg_sq, ← Nat.cast_pow, Int.toNat_natCast, show q ^ 2 - 1 = 3 * (k * (q - 1)) by
      have hk : (q : ℤ) + 1 = 3 * k := by omega
      zify [Q.pos, Nat.one_le_pow 2 q Q.pos]; linear_combination ((q : ℤ) - 1) * hk,
     Nat.mul_div_cancel_left _ (by omega)]
    exact p1_am B fun {F} _ g _ o => p1_ak Q (p1_aH Q B g o D) fun _ => by
     have P := congrArg (· ^ (q - 1)) (sub_eq_zero.mp (by simpa using o.mpr (d m)) : g ((-(7 : p1_h)
      * p1_a p1_k) ^ k) = g (z * 7))
     have l (x : ZMod q) (X : x ≠ 0) : ZMod.castHom dvd_rfl F x ^ (q - 1) = 1 := by
      rw [← map_pow, show x ^ (q - 1) = 1 from p1_a3 Q fun i c => i.injective (by
       simpa [c, Fintype.card_units] using congrArg Units.val (pow_card_eq_one (x := Units.mk0 (i x)
        fun h => X (i.injective (h.trans i.map_zero.symm))))), map_one]
     have s := p1_av (K := ZMod q) Q p1_M N.symm; rw [map_pow, ← pow_mul, map_mul, mul_pow, mul_comm
      k, pow_mul, show g (-7) ^ (q - 1) = 1 by
      simpa [map_neg, map_ofNat] using l (-7) (neg_ne_zero.mpr s), one_pow, one_mul, map_mul,
       mul_pow, show g 7 ^ (q - 1) = 1 by
       simpa [map_ofNat] using l 7 s, mul_one, ← map_pow g z, p1_aS S.1, show (q - 1) % 3 = 1 by
        omega, pow_one, mul_comm] at P; exact o.mp (by rw [map_sub, map_pow, P, sub_self])
 refine p1_aV B T fun {K q} _ _ _ _ _ _ f s o Q l t r c M => ?_
 let v := f (p1_a p1_k); let u y := y ^ 2 + v * y; have F := mt o.mp T
 have C (a : K) : (((univ.filter fun x : K => x ^ 3 = a).card : ℕ) : p1_h) = 1 + p1_d f a + p1_g
  (p1_d f a) := by
  set S := univ.filter fun x : K => x ^ 3 = a; by_cases h : a = 0
  · rw [show S = {0} by ext; simp [S, h]]; simp [h, p1_d]
  · rcases p1_I (f := f) h with i | i
    · rcases p1_az (K := K) (by rw [Nat.card_eq_fintype_card, Fintype.card_units]) with ⟨g, O, _, G⟩
      rcases G (Units.mk0 a h) with ⟨n, H⟩; have := Fintype.one_lt_card (α := K)
      let m := (Fintype.card K - 1) / 3; rcases (show Fintype.card K - 1 ∣ n * m from O ▸
       orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by
       push_cast; rw [pow_mul, show (g : K) ^ n = a from congrArg Units.val H, ← p1_af f M, i,
        map_one]))) with ⟨k, _⟩
      rcases (show n = 3 * k by
       have hm : 3 * m = Fintype.card K - 1 ∧ 0 < m := by omega
       have hk : n * m = (Fintype.card K - 1) * k := by assumption
       exact Nat.eq_of_mul_eq_mul_right hm.2 (by rw [hk, ← hm.1]; ring1)) with
       rfl
      let x := (g ^ k).1; have X : x ≠ 0 := Units.ne_zero _; have Y : a = x ^ 3 := by
       simpa [x, mul_comm 3 k, pow_mul] using (congrArg Units.val H).symm
      have c0 : p1_u (p1_a (1, 0)) := Or.inl p1_w; have c1 : p1_u (p1_a (0, 1)) := Or.inr (Or.inl
       rfl); have c2 : p1_u (p1_a (-1, -1)) := Or.inr (Or.inr rfl)
      have d {y z} (P : p1_u (p1_a y)) (D : p1_u (p1_a z)) (e : y ≠ z) :
        f (p1_a y) ≠ f (p1_a z) := fun j => e (p1_p (p1_as f F P D j))
      rw [i, map_one, show S = {f (p1_a (1, 0)) * x, f (p1_a (0, 1)) * x, f (p1_a (-1, -1)) * x}
       from ext fun y => by
         simp only [S, Y, p1_w, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
         refine ⟨fun j => ?_, fun j => by rcases j with rfl | rfl | rfl <;>
          simp [mul_pow, ← map_pow, p1_P c1, p1_P c2]⟩
         have z := (p1_a7 f (y * x⁻¹)).symm; rw [mul_pow, j, inv_pow, mul_inv_cancel₀ (pow_ne_zero 3
          X), sub_self] at z; simp only [mul_eq_zero, sub_eq_zero, or_assoc] at z
         rcases z with e | e | e <;> (rw [← inv_mul_cancel_right₀ X y, e]; simp),
       card_insert_of_notMem (by simp [X, d c0 c1 (by simp), d c0 c2 (by simp)]),
       card_insert_of_notMem (by simp [X, d c1 c2 (by simp)]), card_singleton]; norm_num
    · rw [show S = ∅ from filter_eq_empty_iff.mpr fun x _ j => by
       have z := congrArg (p1_d f) j; rw [pow_succ, sq, p1_S f F M, p1_S f F M, ← sq, ← pow_succ,
        p1_P (p1_I fun e => h (by simp [← j, e])), ← p1_w] at z
       rcases i with e | e <;> simpa using congrArg Prod.fst (p1_p (z.trans e)),
       card_empty, Nat.cast_zero]
      rcases i with e | e <;> (rw [e, ← p1_x, ← p1_w, ← p1_aj, ← p1_aj, ← p1_C]; rfl)
 have N : cmCurveMinimalAffineCount p1_k p = (univ.filter fun P : K × K => P.1 ^ 3 = u P.2).card :=
  (p1_be f s fun {_} => o.trans A.symm.dvd_iff_dvd_left).trans ((Nat.card_congr
  (Equiv.subtypeEquivRight fun _ => (sub_eq_zero.trans eq_comm).trans (by
  simp only [mem_filter, mem_univ, true_and]; rfl))).trans (Nat.card_eq_fintype_card.trans
  (Fintype.card_coe _)))
 have S : ∑ y, p1_d f (u y) = -p1_a (p1_j p) := by
  have d := p1_I (f := f) (mt o.mp V)
  have e : p1_d f v * p1_d f v = p1_a (p1_l (b.1 + 2 * b.2)) := by
   rw [← sq, ← (p1_Q d).1, p1_as f F d R.1 ((p1_af f M v).trans (c.symm ▸ sub_eq_zero.mp (by
    simpa using o.mpr R.2))), p1_1]
  rw [← p1_7 (mt o.mp V) fun y => p1_d f (u y), sum_congr rfl fun x _ => by
   rw [show u (v * x) = v * v * (x * (x + 1)) by
    dsimp [u]; ring, p1_S f F M, p1_S f F M, e, p1_S f F M], ← mul_sum, p1_bb (h := T) B J f o Q l t
    r c M, mul_neg, ← p1_f, ← p1_6 W J]
 exact (Int.cast_natCast _).trans (congrArg Subtype.val (show ((cmCurveMinimalAffineCount p1_k p :
  ℕ) : p1_h) = p1_c p - (p1_a (p1_j p) + p1_g (p1_a (p1_j p))) by
  rw [N, card_filter, ← univ_product_univ, sum_product, sum_comm, Nat.cast_sum]
  simp only [sum_boole, Nat.cast_id, C, sum_add_distrib, sum_const, card_univ, c, nsmul_eq_mul,
   mul_one, S, ← map_sum, map_neg]
  rw [← Int.cast_natCast (p1_c b).toNat, Int.toNat_of_nonneg (p1_O b), ← p1_aF A]; ring1))
private theorem p1_ag {x} {k : ℕ} (K : k ≠ 0) (h : p1_c x = k) : x ≠ (0, 0) := fun e => K (by
 rw [e] at h; change (0 : ℤ) = k at h; omega)
private theorem p1_aW {w p} {K : Type} [CommRing K] (f : p1_h →+* K) (s : Function.Surjective f) (o
 : ∀ {a}, f a = 0 ↔ p1_a p ∣ a) : cmCurveAffineCount w p = Nat.card { P : K × K // 4 * P.2 ^ 2 - (4
 * P.1 ^ 3 + f (p1_a w) ^ 2) = 0 } := p1_bd f s o (fun x y => p1_L (p1_b (4, 0) (p1_b y y)) (p1_ab
 (p1_b (4, 0) (p1_b x (p1_b x x))) (p1_b w w))) _ fun _ _ => by
  simp only [p1_W, p1_aj, p1_f, p1_t, map_sub, map_add, map_mul, Int.cast_ofNat, map_ofNat]; ring1
open Finset in
private noncomputable def p1_8 (n : ℕ) : Finset (ℤ × ℤ) := (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ))
 n).filter (eisensteinNorm · = n)
private theorem p1_ao (n : ℕ) (x) : x ∈ p1_8 n ↔ p1_c x = n := by
 simp only [p1_8, p1_c, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; exact ⟨And.right,
  fun h => let ⟨a, b, c, d⟩ := p1_aX (Nat.cast_nonneg n) h; ⟨⟨⟨a, b⟩, c, d⟩, h⟩⟩
private noncomputable def p1_q (n : ℕ) : Finset (ℤ × ℤ) := (p1_8 n).filter fun x => x.1 % 3 = 1 ∧
 x.2 % 3 = 0
private theorem p1_v (n : ℕ) (x) : x ∈ p1_q n ↔ p1_c x = n ∧ p1_m x := by
 simp [p1_q, p1_ao, p1_m]
private noncomputable def p1_U (n : ℕ) : ℤ × ℤ := if n = 0 then (0, 0) else ∑ y ∈ p1_q n, p1_j y
private theorem p1_9 {n} (h : n ≠ 0) : p1_a (p1_U n) = ∑ y ∈ p1_q n, p1_a (p1_j y) := by
 dsimp [p1_U]; rw [if_neg h]; exact Finset.cons_induction_on (p1_q n) p1_C fun _ _ _ e => by
  rw [Finset.sum_cons, Finset.sum_cons, ← e]; exact p1_aj _ _
private theorem p1_aJ {y} (Y : p1_m y) : p1_c y % 3 = 1 := by
 have : (y.1 * y.1) % 3 = 1 ∧ (y.1 * y.2) % 3 = 0 ∧ (y.2 * y.2) % 3 = 0 := by
  simp [Int.mul_emod, Y.1, Y.2]
 dsimp [p1_c, eisensteinNorm]; rw [sq, sq]; omega
private theorem p1_aK {p z} {q : ℕ} (Q : Nat.Prime q) (N : p1_c p = q) (D : (q : ℤ) ∣ p1_c z) : p1_a
 p ∣ p1_a z ∨ p1_a (p1_e p) ∣ p1_a z :=
 let ⟨k, K⟩ := D; ((p1_X Q N).dvd_or_dvd (show p1_a p ∣ p1_a z * p1_g (p1_a z) from ⟨p1_g (p1_a p) *
  k, by rw [p1_N, K, ← mul_assoc, p1_N, N]; push_cast; ring1⟩)).imp id
  fun ⟨t, T⟩ => ⟨p1_g t, by simpa [p1_x, p1_1] using congrArg p1_g T⟩
open Finset in
private theorem p1_ap (n : ℕ) : heckeCoeff7 n = p1_i (p1_U n) := by
 by_cases z : n = 0; · simp [z, heckeCoeff7, p1_U, p1_E 0]
 · rw [heckeCoeff7, if_neg z]; change (∑ x ∈ p1_8 n, p1_i (p1_j x)) / 6 = _
   suffices s : ∑ x ∈ p1_8 n, p1_a (p1_j x) = 6 * p1_a (p1_U n) by
    have c := congrArg Subtype.val s; rw [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum] at c
    change ∑ x ∈ p1_8 n, p1_i (p1_j x) = 6 * p1_i (p1_U n) at c; rw [c]; ring1
   rw [p1_9 z]; by_cases t : n % 3 = 0
   · rw [sum_eq_zero fun x h => by
      have d := (p1_aK p1_V (p := (1, -1)) rfl (Int.dvd_of_emod_eq_zero (by
       rw [(p1_ao n x).mp h]; omega))).elim id (dvd_trans ⟨p1_a (1, 1), by rw [← p1_f]; rfl⟩)
      rw [show p1_j x = (0, 0) from if_pos (Or.inl ((p1_H x).mp d)), p1_C],
      sum_eq_zero fun y h => let ⟨a, b⟩ := (p1_v n y).mp h
       absurd (p1_aJ b) (by rw [a]; omega), mul_zero]
   · let U : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}
     have M {u} : u ∈ U ↔ p1_c u = 1 := by simp [U, p1_ax]
     rw [← sum_bij (s := U ×ˢ p1_q n) (fun p _ => p1_b p.1 p.2) (fun p h => (p1_ao n _).mpr (by
       rcases mem_product.mp h with ⟨u, y⟩; rw [p1_D, M.mp u, one_mul, ((p1_v n _).mp y).1]))
      (fun a f b g e => by
       rcases mem_product.mp f, mem_product.mp g with ⟨⟨u, i⟩, w, j⟩; rcases (p1_v n _).mp i, (p1_v
        n _).mp j with ⟨⟨_, p⟩, k, q⟩; have r : p1_b (p1_b (p1_e b.1) a.1) a.2 = b.2 := p1_p (by
        simp only [p1_f, p1_x]; rw [ mul_assoc, ← p1_f, e, p1_f, ← mul_assoc, mul_comm (p1_g _),
         p1_3 (M.mp w), one_mul])
       rw [p1_2 (u := p1_b (p1_e b.1) a.1) (by rw [p1_D, p1_z, M.mp w, M.mp u, one_mul]) p (r.symm ▸
        q), p1_A] at r
       exact Prod.ext (p1_p (mul_right_cancel₀ (fun o => p1_ag z k (p1_p (o.trans p1_C.symm))) (by
        simpa [p1_f, r] using congrArg p1_a e))) r)
      (fun x h => by
       have k := (p1_ao n x).mp h; rcases p1_ae (fun d => t (by
        have : (3 : ℤ) ∣ n := k ▸ p1_F ((p1_H x).mpr d); omega)) with ⟨v, V, P⟩
       exact ⟨(p1_e v, p1_b v x), mem_product.mpr ⟨M.mpr ((p1_z v).trans V), (p1_v n _).mpr ⟨by
        rw [p1_D, V, one_mul, k], P⟩⟩, p1_p (by
        simp only [p1_f, p1_x]; linear_combination p1_a x * p1_3 V)⟩)
      fun _ _ => rfl, sum_product, sum_congr rfl fun u h => sum_congr rfl fun y _ =>
      congrArg p1_a (p1_a6 (M.mp h) y), sum_const, show U.card = 6 by
       dsimp only [U]; repeat rw [card_insert_of_notMem (by simp)]
       rfl, nsmul_eq_mul, Nat.cast_ofNat]
private theorem p1_aL {q : ℕ} (Q : Nat.Prime q) : (q % 3 = 1 → ∃ p, Prime (p1_a p) ∧ p1_c p = q ∧
 p1_m p) ∧ (q % 3 = 2 → ∀ {z}, (q : ℤ) ∣ p1_c z → p1_a (-q, 0) ∣ p1_a z) := by
 rcases p1_a2 (x := (q, 0)) (by simp [Q.ne_zero])
  (mt (p1_G _).mpr (by
   rw [p1_K]; exact ne_of_gt (by exact_mod_cast Nat.one_lt_pow two_ne_zero Q.one_lt)))
  with ⟨p, P, d⟩
 have E {r : ℕ} (R : Nat.Prime r) (h : (r : ℤ) ∣ p1_c (q, 0)) : r = q := (Q.eq_one_or_self_of_dvd _
  (R.dvd_of_dvd_pow (by simpa [p1_K] using Int.natCast_dvd.mp h))).resolve_left R.ne_one
 rcases p1_aR P with a | ⟨r, R, _, N⟩ | ⟨r, R, _, a⟩
 · have := E p1_V (p1_F (dvd_trans a.dvd d)); exact ⟨fun _ => by omega, fun _ => by omega⟩
 · rcases E R (N ▸ p1_F d) with rfl
   rcases p1_ae (fun h => by have : (3 : ℤ) ∣ r := N ▸ p1_F ((p1_H p).mpr h); omega) with ⟨u, U, s⟩
   exact ⟨fun _ => ⟨p1_b u p, Associated.prime ⟨((p1_G u).mp U).unit, by simp [p1_f, mul_comm]⟩ P,
    by rw [p1_D, U, one_mul, N], s⟩, fun _ => by omega⟩
 · rcases E R (dvd_trans ⟨r, (p1_K r).trans (sq _)⟩ (p1_F (dvd_trans a.dvd d))) with rfl
   exact ⟨fun _ => by
    omega, fun _ {z} ⟨k, K⟩ => (((a.symm.trans ⟨-1, by simp [p1_t]⟩ : Associated _ (p1_a (-(r : ℤ),
     0))).prime P).dvd_or_dvd
     (show p1_a (-(r : ℤ), 0) ∣ p1_a z * p1_g (p1_a z) from ⟨-(k : p1_h), by
      rw [p1_N, K, p1_t]; push_cast; ring1⟩)).elim id
     fun ⟨t, T⟩ => ⟨p1_g t, by simpa [p1_1, p1_t] using congrArg p1_g T⟩⟩
private theorem p1_aa {a z} {d m : ℕ} (D : d ≠ 0) (N : p1_c a = d) (P : p1_m a) : z ∈ (p1_q m).image
 (p1_b a) ↔ z ∈ p1_q (d * m) ∧ p1_a a ∣ p1_a z := by
 simp only [Finset.mem_image, p1_v]; refine ⟨fun ⟨w, ⟨n, p⟩, e⟩ => e ▸ ⟨⟨by
  rw [p1_D, N, n, Nat.cast_mul], p1_aE P p⟩, p1_f a w ▸ dvd_mul_right _ _⟩, fun ⟨⟨n, p⟩, g⟩ => ?_⟩
 rcases (p1_o a z).mpr g with ⟨w, rfl⟩; change p1_m (p1_b a w) at p
 rcases p1_ae (fun h => by
  have := (p1_H _).mp (p1_f a w ▸ dvd_mul_of_dvd_right ((p1_H w).mpr h) _)
  have := p.1; have := p.2; omega) with ⟨v, V, q⟩
 have u := p1_2 ((p1_z v).trans V) (p1_aE P q) ((show p1_b a w = p1_b (p1_e v) (p1_b a (p1_b v w))
  from p1_p (by simp only [p1_f, p1_x]; linear_combination -p1_a a * p1_a w * p1_3 V)) ▸ p)
 rw [← p1_y v, u, show p1_e (1, 0) = (1, 0) from rfl, p1_A] at q; exact ⟨w, ⟨mul_left_cancel₀
  (Nat.cast_ne_zero.mpr D) (by change p1_c (p1_b a w) = _ at n; rwa [p1_D, N, Nat.cast_mul] at n),
  q⟩, rfl⟩
private theorem p1_aM {a} {m : ℕ} (A : a ≠ (0, 0)) (M : m ≠ 0) : ∑ z ∈ (p1_q m).image (p1_b a), p1_a
 (p1_j z) = p1_a (p1_j a) * p1_a (p1_U m) := by
 rw [Finset.sum_image fun _ _ _ _ e => p1_p (mul_left_cancel₀ (fun h => A (p1_p (h.trans
  p1_C.symm))) (by simpa [p1_f] using congrArg p1_a e)), p1_9 M, Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _ => by rw [p1_aU, p1_f]
open Finset in
private theorem p1_bg {p} {q : ℕ} (Q : Nat.Prime q) (N : p1_c p = q) (R : p1_m p) : p1_a (p1_U q) =
 p1_a (p1_j p) + p1_a (p1_j (p1_e p)) ∧ ¬ p1_a p ∣ p1_a (p1_e p) := by
 have M : p1_c (p1_e p) = q := (p1_z p).trans N; have S := p1_aT R; have D : ¬ p1_a p ∣ p1_a (p1_e
  p) := fun d => by
  rcases p1_ac (p1_ag Q.ne_zero N) d (N.trans M.symm) with ⟨u, U, e⟩
  rw [p1_2 U R (e ▸ S), p1_A] at e; have z : p.2 = 0 := by
   have := congrArg Prod.snd e; dsimp [p1_e, eisensteinConj] at this; omega
  have s : p.1.natAbs ^ 2 = q := Int.ofNat.inj (show ((p.1.natAbs ^ 2 : ℕ) : ℤ) = q by
   rw [Nat.cast_pow, Int.natAbs_sq, ← p1_K, ← N, show p = (p.1, 0) from Prod.ext rfl z])
  have := Q.two_le
  rcases Q.eq_one_or_self_of_dvd _ ⟨_, (sq p.1.natAbs ▸ s).symm⟩ with h | h
  · rw [h] at s; omega
  · have := Nat.eq_of_mul_eq_mul_left Q.pos
     (show q * 1 = q * q by rw [mul_one, ← sq]; exact (h ▸ s).symm)
    omega
 have u {a z} (n : p1_c a = q) (r : p1_m a) : z ∈ p1_q q ∧ p1_a a ∣ p1_a z ↔ z = a := ⟨fun ⟨h, d⟩ =>
  let ⟨k, s⟩ := (p1_v q z).mp h
   let ⟨v, V, e⟩ := p1_ac (p1_ag Q.ne_zero n) d (n.trans k.symm)
   (p1_2 V r (e ▸ s) ▸ e).trans (p1_A a), fun e => e.symm ▸ ⟨(p1_v q a).mpr ⟨n, r⟩, dvd_rfl⟩⟩
 rw [p1_9 Q.ne_zero, show p1_q q = {p, p1_e p} from ext fun z => by
  simp only [mem_insert, mem_singleton, ← u N R, ← u M S]
  exact ⟨fun h => (p1_aK Q N (by rw [((p1_v q z).mp h).1])).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim
   And.left And.left⟩, sum_pair fun e : p = p1_e p => D (e ▸ dvd_rfl)]
 exact ⟨rfl, D⟩

/-- Both `varpi = 1 + 3 * omega` and `conj(varpi) = -2 - 3 * omega` are split prime factors of
`p = 7` in `K = Q(sqrt(-3))`. -/
theorem split_prime_seven_factors :
    IsSplitPrimeFactor 7 varpi7 ∧ IsSplitPrimeFactor 7 varpi7Conj := by
 exact ⟨⟨p1_M, by omega, rfl⟩, ⟨p1_M, by omega, rfl⟩⟩

/-- Both `eps_7` and `conj(eps_7)` are cubic Dirichlet characters modulo `189`. -/
theorem eps7_cubic_dirichlet_char :
    IsCubicDirichletChar 189 eps7 ∧
      IsCubicDirichletChar 189 (fun u : ℤ => starRingEnd ℂ (eps7 u)) := by
 have g (a b : ℤ) : Int.gcd (a * b) 189 = 1 ↔ Int.gcd a 189 = 1 ∧ Int.gcd b 189 = 1 := by
  change Nat.Coprime _ _ ↔ _; rw [Int.natAbs_mul, Nat.coprime_mul_iff_left]; rfl
 have t : Int.gcd 2 189 = 1 := (p1_5 2).mpr (by omega)
 have h : IsCubicDirichletChar 189 eps7 := ⟨⟨by omega, by
  simpa [eps7, show eps7Int 1 = (1, 0) from rfl, p1_i] using p1_E 1, fun a b => by
   dsimp [eps7]; by_cases e : Int.gcd (a * b) 189 = 1
   · rw [if_pos e, if_pos ((g a b).mp e).1, if_pos ((g a b).mp e).2]
     exact (congrArg p1_i (p1_aD a b)).trans (p1_ah _ _)
   · rw [if_neg e]; by_cases c : Int.gcd a 189 = 1
     · rw [if_neg fun d => e ((g a b).mpr ⟨c, d⟩), mul_zero]
     · rw [if_neg c, zero_mul],
  fun a => by
   have : Int.gcd (a + 189) 189 = 1 ↔ Int.gcd a 189 = 1 := by simp only [p1_5]; omega
   dsimp [eps7]; split_ifs <;> first | exact congrArg _ (p1_aC (by omega)) | simp_all,
  fun _ h => if_neg h⟩,
  fun a A => by change Int.gcd a 189 = 1 at A; dsimp [eps7]; rw [if_pos A]
                exact congrArg Subtype.val (p1_P (p1_at ((p1_5 a).mp A).2)),
  2, t, fun c => absurd (p1_aN ((if_pos t).symm.trans (c.trans (by simpa using (p1_E 1).symm)))) (by
   simp [eps7Int])⟩
 rcases h with ⟨⟨p, o, m, r, z⟩, c, a, A, d⟩; exact ⟨⟨⟨p, o, m, r, z⟩, c, a, A, d⟩, ⟨⟨p, by
  simp [o], fun _ _ => by simp [m], fun _ => congrArg _ (r _), fun x X => by simp [z x X]⟩, fun x X
  => by rw [← map_pow, c x X, map_one], a, A, fun e => d (by
  simpa using congrArg (starRingEnd ℂ) e)⟩⟩

/-- The character `heckeChar7` is the algebraic Hecke character of exact conductor
`(3 * varpi) = (3 + 9 * omega)` associated to `E : y^2 = x^3 + varpi^2 / 4` at
`varpi = 1 + 3 * omega`. -/
theorem heckeChar7_cm_curve_character :
    IsCMCurveHeckeCharacter varpi7 conductor7 heckeChar7 := by
 refine ⟨by simp [conductor7], by
  simpa [heckeChar7, show heckeChar7Int (1, 0) = (1, 0) from rfl, p1_i] using p1_E 1, fun x y =>
   (congrArg p1_i (p1_aU x y)).trans (p1_ah _ _), fun u U => (congrArg p1_i ((show p1_b u (1, 0) = u
   from p1_p (by simp [p1_f, p1_w])) ▸ (p1_a6 U (1, 0)).trans (show p1_j (1, 0) = (1, 0) from
   rfl))).trans (by simpa using p1_E 1), fun x X => (congrArg p1_i (if_pos (by
   have := mt (p1_a4 x).mpr X; omega) : p1_j x = (0, 0))).trans
   (by simpa using p1_E 0),
  fun x X => congrArg p1_i (by
   have d := p1_al ▸ (p1_o _ _).mp X
   rcases (p1_ad 3 _).mp (dvd_trans (dvd_mul_left _ _) d) with ⟨a, b⟩
   have s := (p1_Z _).mp (dvd_trans (dvd_mul_right _ _) d); dsimp [eisensteinSub] at a b s
   have e := p1_6 (x := x) (u := (1, 0)) rfl (by rw [p1_A]; exact ⟨by omega, by omega⟩)
   rwa [p1_A, p1_aC (by omega : (x.1 + 2 * x.2) % 7 = 1 % 7), show p1_l 1 = (1, 0) from rfl, p1_A]
    at e),
  fun f D N H => ?_, fun p P N => ?_⟩
 · have F := p1_al ▸ (p1_o _ _).mp D
   have B x c d (h : (p1_j x).1 ≠ x.1) := h (congrArg Prod.fst (p1_aN (H x ((p1_a4 x).mpr c) ((p1_o
    _ _).mpr d)))); by_cases V : p1_a p1_k ∣ p1_a f
   · rcases (p1_o _ _).mpr V with ⟨g, rfl⟩
     have t := (mul_dvd_mul_iff_left p1_Y.ne_zero).mp (p1_f p1_k g ▸ F)
     refine B (5, 5) (by omega) (by
      change p1_a (p1_b p1_k g) ∣ p1_a (p1_L _ _); rw [p1_f, show p1_a (p1_L (5, 5) (1, 0)) = p1_a
       p1_k * p1_a (1, -1) by rw [← p1_f]; rfl]
      refine mul_dvd_mul_left _ ?_; rcases p1_F t with ⟨k, K⟩; change 9 = p1_c g * k at K
      by_cases o : p1_c g = 1; · exact ((p1_G g).mp o).dvd
      · by_cases n : p1_c g = 9
        · rcases p1_ac (p1_ag (k := 9) (by omega) n) t n with ⟨u, U, e⟩
          exact (N ((p1_o _ _).mpr ⟨p1_g (p1_a u), by
           change p1_a (p1_b p1_k g) = p1_a p1_0 * _; rw [p1_al, p1_f, e, p1_f, mul_assoc,
            mul_right_comm (p1_a u), p1_3 U, one_mul]⟩)).elim
        · have := p1_ar (x := g) fun e => by rw [e] at K; change (9 : ℤ) = 0 * k at K; omega
          exact (p1_aA (p1_X p1_V (by
           by_contra c; have : p1_c g ≠ 2 := fun r => by rw [r] at K; omega
           have hg4 : 4 ≤ p1_c g := by omega
           have : 0 < k ∧ k ≤ 2 := ⟨by
            by_contra hk
            have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ p1_c g) (by omega : k ≤ 0)
            omega, by
            by_contra hk
            have := mul_le_mul hg4 (by omega : (3 : ℤ) ≤ k) (by omega) (by omega); omega⟩
           rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> omega)) t).symm.dvd)
      (by dsimp [p1_j, heckeChar7Int, eps7Int, eisensteinMul]; omega)
   · exact B (4, 0) (by omega) ((p1_ay p1_Y.irreducible V).symm.dvd_of_dvd_mul_left F)
      (by dsimp [p1_j, heckeChar7Int, eps7Int, eisensteinMul]; omega)
 · have h : ¬ p1_a p ∣ p1_a (2, 0) * p1_a p1_0 := p1_f (2, 0) p1_0 ▸ mt (p1_o _ _).mpr N
   rw [show cmCurveAffineCount varpi7 p = cmCurveMinimalAffineCount p1_k p from p1_am ((p1_aZ p).mp
    P) fun {K} _ f s o => by
    let w := f (p1_a p1_k); have t : (2 : K) ≠ 0 := fun e => h (dvd_mul_of_dvd_left (o.mp (by
     rw [p1_t, Int.cast_ofNat, map_ofNat]; exact e)) _)
    rw [p1_aW f s o, p1_be f s o]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr (.refl _) (Equiv.addRight (-(2⁻¹ *
     w)))) fun Q => (show 4 * Q.2 ^ 2 - (4 * Q.1 ^ 3 + w ^ 2) = (2 * 2) * ((Q.2 + -(2⁻¹ * w)) ^ 2 +
     w * (Q.2 + -(2⁻¹ * w)) - Q.1 ^ 3) by field_simp; ring1) ▸ mul_eq_zero_iff_left (mul_ne_zero t
     t))]
   exact p1_bf p P fun c => h (dvd_mul_of_dvd_right ((p1_o _ _).mp c) _)

/-- On the global integral model `y^2 + varpi * y = x^3`, the Frobenius trace identity
`#E(O_K / (pi)) = N(pi) + 1 - (psi(pi) + conj(psi(pi)))` holds at every good prime ideal `pi` not
dividing `3 * varpi` (including the inert prime `(2)` over `F_4`, where `#E(F_4) = 3`). -/
theorem heckeChar7_minimal_model_all_good_primes :
    ∀ pi : ℤ × ℤ, IsEisensteinPrime pi →
      ¬ EisensteinDvd pi conductor7 →
      ((cmCurveMinimalAffineCount varpi7 pi : ℤ) : ℂ) =
        (eisensteinNorm pi : ℂ) - (heckeChar7 pi + starRingEnd ℂ (heckeChar7 pi)) := by
 exact p1_bf

/-- The conjugate character `heckeChar7Conj` is the algebraic Hecke character of exact conductor
`(3 * conj(varpi)) = (-6 - 9 * omega)` associated to `E' : y^2 = x^3 + conj(varpi)^2 / 4`. -/
theorem heckeChar7Conj_cm_curve_character :
    IsCMCurveHeckeCharacter varpi7Conj conductor7Conj heckeChar7Conj := by
 rcases heckeChar7_cm_curve_character with ⟨_, o, m, u, z, c, g, t⟩
 have e x : heckeChar7Conj x = starRingEnd ℂ (heckeChar7 (p1_e x)) := (p1_ai _).symm
 have M x y : p1_e (eisensteinMul x y) = eisensteinMul (p1_e x) (p1_e y) := by
  ext <;> dsimp [p1_e, eisensteinConj, eisensteinMul] <;> ring1
 have S x y : p1_e (eisensteinSub x y) = eisensteinSub (p1_e x) (p1_e y) := by
  ext <;> dsimp [p1_e, eisensteinConj, eisensteinSub] <;> ring1
 have d {x y} : EisensteinDvd x y → EisensteinDvd (p1_e x) (p1_e y) := fun ⟨w, h⟩ => ⟨p1_e w,
  (congrArg p1_e h).trans (M _ _)⟩; have K : p1_e conductor7 = conductor7Conj := rfl
 have I : p1_e (1, 0) = (1, 0) := rfl
 have C x : EisensteinCoprime x conductor7Conj ↔ EisensteinCoprime (p1_e x) conductor7 := ⟨fun r w a
  b => (p1_z w).symm.trans (r _ (by simpa [p1_y] using d a) (K ▸ d b)), fun r w a b => (p1_z
  w).symm.trans (r _ (d a) (by simpa [← K, p1_y] using d b))⟩
 refine ⟨by simp [conductor7Conj], by simp [e, I, o], fun _ _ => by simp [e, M, m], fun _ h => by
  rw [e, u _ ((p1_z _).trans h), map_one], fun x r => by
   rw [e, z _ (mt (C x).mpr r), map_zero], fun x r => by
   rw [e, c _ (by simpa [← K, p1_y, S, I] using d r)]; exact (p1_ai _).trans (congrArg _ (p1_y x)),
  fun f D N H => g (p1_e f) (by simpa [← K, p1_y] using d D)
   (fun r => N (by simpa [K, p1_y] using d r)) fun x r h => by
    have q := H (p1_e x) ((C _).mpr (by rwa [p1_y])) (by simpa [p1_y, S, I] using d h)
    rw [e, p1_y] at q; simpa [p1_i] using congrArg (starRingEnd ℂ) (q.trans (p1_ai x).symm),
  fun p P N => ?_⟩
 rw [p1_aW ((p1_R (p1_e p)).comp p1_g) (Quotient.ind' fun w => ⟨p1_g w, congrArg _ (p1_1 w)⟩) (fun
  {_} => p1_4.trans ⟨fun ⟨w, r⟩ => ⟨p1_g w, by simpa [p1_1, p1_x] using congrArg p1_g r⟩, fun ⟨w, r⟩
  => ⟨p1_g w, by simp [r, p1_x]⟩⟩), show ((p1_R (p1_e p)).comp p1_g) (p1_a varpi7Conj) = p1_R (p1_e
  p) (p1_a varpi7) from congrArg _ (p1_x varpi7Conj).symm, ← p1_aW (p1_R (p1_e p))
  Quotient.mk''_surjective (fun {_} => p1_4), t _ ⟨fun w => P.1 (p1_y p ▸ congrArg p1_e w), fun w =>
  P.2.1 ((p1_z p).symm.trans w), fun _ _ h => (P.2.2 _ _ (by simpa [p1_y, M] using d h)).imp (by
  simpa [p1_y] using d ·) (by simpa [p1_y] using d ·)⟩ fun r => N (by
  simpa [p1_y, M, show p1_e (6, 0) = (6, 0) from rfl, show p1_e varpi7 = varpi7Conj from rfl] using
   d r), show eisensteinNorm (p1_e p) = eisensteinNorm p from p1_z p, e, starRingEnd_self_apply,
  add_comm]

/-- Exact initial values and Hecke multiplicativity of the theta coefficients `heckeCoeff7` and
`heckeCoeff7Conj`. -/
theorem heckeCoeff7_multiplicative :
    IsHeckeThetaCoeffs heckeChar7 heckeCoeff7 ∧
      IsHeckeThetaCoeffs heckeChar7Conj heckeCoeff7Conj ∧
      heckeCoeff7 0 = 0 ∧
      heckeCoeff7 1 = 1 ∧
      heckeCoeff7 2 = 0 ∧
      heckeCoeff7 7 = eisensteinToComplex (-2, -3) ∧
      (∀ n : ℕ, n % 3 ≠ 1 → heckeCoeff7 n = 0) ∧
      (∀ m n : ℕ, Nat.Coprime m n → heckeCoeff7 (m * n) = heckeCoeff7 m * heckeCoeff7 n) ∧
      ∀ q k : ℕ, Nat.Prime q →
        heckeCoeff7 (q ^ (k + 2)) =
          heckeCoeff7 q * heckeCoeff7 (q ^ (k + 1)) -
            eps7 (q : ℤ) * (q : ℂ) * heckeCoeff7 (q ^ k) := by
 have T : IsHeckeThetaCoeffs heckeChar7 heckeCoeff7 := ⟨rfl, fun n _ => by
  dsimp [heckeCoeff7]; rw [if_neg (by omega)]; ring1⟩
 have Z {n} (h : n % 3 ≠ 1) : heckeCoeff7 n = 0 := by
  rw [p1_ap, p1_U]; split_ifs; · simpa using p1_E 0
  · rw [Finset.sum_eq_zero fun y Y => let ⟨a, b⟩ := (p1_v n y).mp Y
     absurd (p1_aJ b) (by rw [a]; omega)]
    simpa [show (0 : ℤ × ℤ) = (0, 0) from rfl] using p1_E 0
 have O : p1_q 1 = {(1, 0)} := Finset.ext fun x => by
  rw [p1_v, Finset.mem_singleton, Nat.cast_one]
  exact ⟨fun ⟨n, p⟩ => by rcases (p1_ax x).mp n with rfl | rfl | rfl | rfl | rfl | rfl <;>
   simp_all [p1_m], fun e => e ▸ ⟨rfl, rfl, rfl⟩⟩
 refine ⟨T, ⟨by simp [heckeCoeff7Conj, T.1], fun n h => by
   have j {x} (r : x ∈ p1_8 n) : p1_e x ∈ p1_8 n := (p1_ao n _).mpr ((p1_z _).trans ((p1_ao n _).mp
    r)); have c := congrArg (starRingEnd ℂ) (T.2 n h); simp only [map_mul, map_ofNat, map_sum] at c
   rw [heckeCoeff7Conj, c]; exact Finset.sum_nbij' p1_e p1_e (fun _ => j) (fun _ => j)
    (fun x _ => p1_y x) (fun x _ => p1_y x) fun x _ => by
     dsimp [heckeChar7, heckeChar7Conj]; rw [show eisensteinConj (p1_e x) = x from p1_y x]
     exact p1_ai _⟩,
  rfl, by simp [p1_ap, p1_U, O, show p1_j (1, 0) = (1, 0) from rfl, p1_E 1],
  Z (by omega), (p1_ap 7).trans (congrArg Subtype.val (by
   simpa [show p1_j p1_k = (0, 0) from rfl, p1_C, show p1_j (p1_e p1_k) = (-2, -3) from rfl] using
    (p1_bg (p := p1_k) p1_M rfl ⟨rfl, rfl⟩).1)),
  fun _ => Z, fun m n C => ?_, fun q k Q => ?_⟩
 · simp only [p1_ap, ← p1_ah]; congr 1
   have S a : a.Coprime n → ∀ z ∈ p1_q (a * n), ∃ x ∈ p1_q a, ∃ y ∈ p1_q n, z = p1_b x y :=
    Nat.strong_induction_on a fun a i c z h => by
     rcases (p1_v _ z).mp h with ⟨N, P⟩; by_cases o : a = 0; · subst o; exact absurd (p1_aJ P) (by
      simp [N])
     · by_cases l : a = 1; · subst l; exact ⟨(1, 0), by simp [O], z, by
        simpa using h, (p1_A z).symm⟩
       · rcases Nat.exists_prime_and_dvd l with ⟨q, Q, k, rfl⟩
         have t : q % 3 ≠ 0 := fun e => by
          rcases (Q.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero e)).resolve_left (by omega) with
           rfl
          have := p1_aJ P; rw [Nat.mul_assoc, Nat.cast_mul] at N; omega
         have B p (d b : ℕ) (g : 1 < d) (e : q * k = d * b) (u : p1_c p = d) (r : p1_m p)
           (D : p1_a p ∣ p1_a z) : ∃ x ∈ p1_q (q * k), ∃ y ∈ p1_q n, z = p1_b x y := by
          have f : d ≠ 0 := by omega
          rcases Finset.mem_image.mp ((p1_aa f u r).mpr ⟨by rwa [← Nat.mul_assoc, ← e], D⟩) with ⟨w,
           W, rfl⟩; have : 0 < b := Nat.pos_of_ne_zero fun s => o (by simp [e, s]); rcases i b (by
           rw [e]; exact lt_mul_of_one_lt_left ‹0 < b› (by omega))
           (c.coprime_dvd_left ⟨d, e.trans (mul_comm d b)⟩)
           w W with ⟨x, X, y, Y, rfl⟩
          exact ⟨p1_b p x, e.symm ▸ ((p1_aa f u r).mp (Finset.mem_image_of_mem _ X)).1, y, Y, p1_p
           (by simp [p1_f, mul_assoc])⟩
         have D : (q : ℤ) ∣ p1_c z := ⟨(k * n : ℕ), by rw [N]; push_cast; ring1⟩
         rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with s | s
         · rcases (p1_aL Q).1 s with ⟨p, _, u, r⟩
           exact (p1_aK Q u D).elim (B p q k Q.one_lt rfl u r)
            (B _ q k Q.one_lt rfl ((p1_z p).trans u) (p1_aT r))
         · have d := (p1_aL Q).2 s D; rcases (p1_o _ _).mpr d with ⟨w, W⟩
           have u := p1_D (-q, 0) w; dsimp [p1_b] at u; rw [W, u, p1_K, neg_sq] at N
           rcases (Q.dvd_mul.mp (Int.natCast_dvd_natCast.mp ⟨p1_c w, mul_left_cancel₀ (b := ((k * n
            : ℕ) : ℤ)) (Nat.cast_ne_zero.mpr Q.ne_zero) (by
            push_cast at N ⊢; linarith)⟩)).resolve_right
            (fun y => Q.not_dvd_one (c ▸ Nat.dvd_gcd (dvd_mul_right q k) y)) with ⟨b, E⟩
           exact B (-q, 0) (q ^ 2) b (Nat.one_lt_pow two_ne_zero Q.one_lt) (by rw [E]; ring1)
            (by simp [p1_K]) ⟨by dsimp; omega, rfl⟩ d
   by_cases h : m = 0 ∨ n = 0; · rcases h with rfl | rfl <;> simp [p1_U, p1_b, eisensteinMul]
   · apply p1_p; rw [p1_9 (Nat.mul_ne_zero (mt Or.inl h) (mt Or.inr h)), p1_f, p1_9 (mt Or.inl h),
      p1_9 (mt Or.inr h), Finset.sum_mul]
     simp only [Finset.mul_sum, ← Finset.sum_product', ← p1_f, ← p1_aU]; symm
     refine Finset.sum_bij (fun p _ => p1_b p.1 p.2)
      (fun p f => by
       rcases Finset.mem_product.mp f with ⟨a, b⟩; rcases (p1_v m _).mp a, (p1_v n _).mp b with ⟨⟨u,
        v⟩, w, y⟩
       exact (p1_v (m * n) _).mpr ⟨by rw [p1_D, u, w, Nat.cast_mul], p1_aE v y⟩)
      (fun a f b l e => by
       rcases (p1_v m a.1).mp (Finset.mem_product.mp f).1, (p1_v m b.1).mp (Finset.mem_product.mp
        l).1 with ⟨⟨u, r⟩, w, y⟩; rcases p1_aY a.1 b.2 with ⟨g, i, j, s, t, G⟩; have D {x k} (K :
        p1_c x = (k : ℕ)) (d : p1_a g ∣ p1_a x) : (p1_c g).toNat ∣ k := Int.natCast_dvd_natCast.mp
        (by rw [Int.toNat_of_nonneg (p1_O g), ← K]; exact p1_F d)
       have := Nat.dvd_one.mp (C ▸ Nat.dvd_gcd (D u i) (D ((p1_v n b.2).mp (Finset.mem_product.mp
        l).2).1 j)); have V := mul_comm (p1_a g) _ ▸ p1_3 (by have := p1_O g; omega)
       have N := p1_ag (mt Or.inl h) u; rcases p1_ac N (IsCoprime.dvd_of_dvd_mul_right (x := p1_a
        a.1) (z := p1_a b.2) ⟨p1_g (p1_a g) * s, p1_g (p1_a g) * t, by rw [← V, G]; ring⟩ ⟨p1_a a.2,
        by simpa [p1_f] using (congrArg p1_a e).symm⟩) (u.trans w.symm) with ⟨v, U, q⟩
       have E : a.1 = b.1 := ((p1_2 U r (q ▸ y) ▸ q).trans (p1_A _)).symm
       exact Prod.ext E (p1_p (mul_left_cancel₀ (fun o => N (p1_p (o.trans p1_C.symm))) (by
        simpa [p1_f, E] using congrArg p1_a e))))
      (fun z f => let ⟨x, X, y, Y, e⟩ := S m C z f; ⟨(x, y), Finset.mem_product.mpr ⟨X, Y⟩, e.symm⟩)
      fun _ _ => rfl
 · have P m : q ^ m ≠ 0 := (Nat.pow_pos Q.pos).ne'
   have D {z} (h : z ∈ p1_q (q ^ (k + 2))) : (q : ℤ) ∣ p1_c z := ⟨(q ^ (k + 1) : ℕ), by
    rw [((p1_v _ z).mp h).1, pow_succ']; push_cast; rfl⟩
   have E {a : ℤ} (m : a % 3 = 1) : p1_i (p1_j (a, 0)) = eps7 a * a := by
    rw [p1_6 (u := (1, 0)) rfl (by rw [p1_A]; exact ⟨m, rfl⟩), p1_A, p1_ah, p1_E, mul_zero,
     add_zero]; congr 1; dsimp [eps7]; by_cases h : a % 7 = 0
    · rw [if_neg (by rw [p1_5]; omega), show p1_l a = (0, 0) from if_pos h]; simpa using p1_E 0
    · exact (if_pos (by rw [p1_5]; omega)).symm
   rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with m | m | m
   · rcases (Q.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero m)).resolve_left (by omega) with rfl
     simp [Z (show 3 ^ (k + 2) % 3 ≠ 1 by rw [pow_succ]; omega), Z (by omega : 3 % 3 ≠ 1), show eps7
      3 = 0 from if_neg (by rw [p1_5]; omega)]
   · rcases (p1_aL Q).1 m with ⟨p, I, N, R⟩; rcases p1_bg Q N R with ⟨A, d⟩
     let j := p1_e p; have M : p1_c j = q := (p1_z p).trans N; have S := p1_aT R
     have F : p1_a p * p1_a j = p1_a (q, 0) := by rw [← p1_f, p1_aP, N]
     have u := Finset.sum_union_inter (s₁ := (p1_q (q ^ (k + 1))).image (p1_b p))
      (s₂ := (p1_q (q ^ (k + 1))).image (p1_b j)) (f := fun z => p1_a (p1_j z))
     rw [show _ ∪ _ = p1_q (q ^ (k + 2)) from Finset.ext fun z => by
       simp only [Finset.mem_union, p1_aa Q.ne_zero N R, p1_aa Q.ne_zero M S, ← pow_succ']
       exact ⟨fun h => h.elim And.left And.left, fun h => (p1_aK Q N (D h)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩,
      show _ ∩ _ = (p1_q (q ^ k)).image (p1_b (q, 0)) from Finset.ext fun z => by
       simp only [Finset.mem_inter, p1_aa Q.ne_zero N R, p1_aa Q.ne_zero M S, p1_aa (P 2) (show p1_c
        (q, 0) = (q ^ 2 : ℕ) by simp [p1_K]) ⟨by dsimp; omega, rfl⟩, show q * q ^ (k + 1) = q ^ 2 *
        q ^ k by ring1]
       exact ⟨fun ⟨⟨h, a⟩, _, b⟩ => ⟨h, F ▸ (p1_ay I.irreducible d).mul_dvd a b⟩, fun ⟨h, g⟩ => ⟨⟨h,
        dvd_trans ⟨_, F.symm⟩ g⟩, h, dvd_trans ⟨_, F.symm.trans (mul_comm _ _)⟩ g⟩⟩,
      ← p1_9 (P _), p1_aM (by simp [Q.ne_zero]) (P k), p1_aM (p1_ag Q.ne_zero N) (P _),
      p1_aM (p1_ag Q.ne_zero M) (P _), ← add_mul, ← A] at u
     have v : p1_i _ + p1_i (p1_j (q, 0)) * p1_i _ = p1_i _ * p1_i _ := congrArg Subtype.val u
     simp only [p1_ap]; rw [E (by omega)] at v; exact eq_sub_of_add_eq v
   · have u := congrArg Subtype.val ((p1_9 (P _)).trans ((show p1_q (q ^ (k + 2)) = (p1_q (q ^
      k)).image (p1_b (-q, 0)) from Finset.ext fun z => by
        rw [p1_aa (P 2) (by simp [p1_K]) ⟨by dsimp; omega, rfl⟩, ← pow_add, add_comm 2]
        exact ⟨fun h => ⟨h, (p1_aL Q).2 m (D h)⟩, And.left⟩).symm ▸
       p1_aM (by simp [Q.ne_zero]) (P k)))
     have g : (q : ℤ) % 7 ≠ 0 := fun e => absurd (Q.eq_one_or_self_of_dvd 7
      (Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero e))) (by omega); rw [Z (by
      omega : q % 3 ≠ 1)]; simp only [p1_ap, zero_mul, zero_sub]
     exact u.trans (by
      change p1_i (p1_j _) * p1_i _ = _; rw [E (by omega), show eps7 (-(q : ℤ)) = eps7 q by
       rw [eps7, eps7, if_pos ((p1_5 _).mpr (by omega)), if_pos ((p1_5 _).mpr (by omega))]
       exact congrArg p1_i (show p1_l (-(q : ℤ)) = p1_l q by
        simpa [show p1_l (-1) = (1, 0) from rfl, p1_A] using p1_aD (-1) q)]; push_cast; ring1)

private noncomputable def p2_J := starRingEnd ℂ
private theorem p2_rp (n : ℕ) [n.AtLeastTwo] : (0 : ℝ) < ofNat(n) :=
 Nat.cast_pos.mpr (zero_lt_two.trans_le Nat.AtLeastTwo.prop)
private theorem p2_mi (n : ℕ) [n.AtLeastTwo] {z : ℂ} (h : 0 < z.im) : 0 < (ofNat(n)*z).im:=by
 rw [Complex.mul_im,Complex.im_ofNat,Complex.re_ofNat,zero_mul,add_zero]
 exact mul_pos (Nat.cast_pos.mpr (zero_lt_two.trans_le Nat.AtLeastTwo.prop)) h
private noncomputable def p2_f:=heckeTheta7
private noncomputable def p2_a:=heckeCoeff7
private noncomputable def p2_F:=heckeTheta7Conj
private noncomputable def p2_S:=slashTwo
private noncomputable def p2_o:=moebiusAct
private noncomputable def p2_w:=omegaComplex
private noncomputable def p2_C:=eisensteinToComplex
private def p2_N:=eisensteinNorm
private def p2_M:=eisensteinMul
private theorem p2_p3 : 3 < Real.pi:=by
 have h:=Real.sin_lt (div_pos Real.pi_pos (p2_rp 6))
 rw [Real.sin_pi_div_six] at h; linarith
private theorem p2_X : 0 < Real.sqrt 3:=Real.sqrt_pos.mpr three_pos
private theorem p2_5 : (Real.sqrt 3 : ℂ)^2 = 3:=by norm_cast; exact Real.sq_sqrt three_pos.le
private theorem p2_s : (Real.sqrt 3 : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr p2_X.ne'
private theorem p2_k : p2_w^2 = -p2_w - 1:=by
 rw [p2_w,omegaComplex]; linear_combination Complex.I^2/4*p2_5 + 3/4*Complex.I_sq
private theorem p2_W : p2_w^3 = 1:=by linear_combination (p2_w - 1)*p2_k
open Complex in
private theorem p2_O : p2_w.re = -1/2 ∧ p2_w.im = Real.sqrt 3/2:=by
 simp only [p2_w,omegaComplex,add_div,neg_re,neg_im,one_re,one_im,div_ofNat_re,div_ofNat_im,
  add_re,add_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]; norm_num
open Complex in
private theorem p2_cw : p2_J p2_w = p2_w^2 :=
 p2_k.symm ▸ Complex.ext (by simp only [p2_J,conj_re,sub_re,neg_re,one_re,p2_O.1]; ring1)
  (by simp only [p2_J,conj_im,sub_im,neg_im,one_im,p2_O.2]; ring1)
open Complex Real in
private noncomputable def p2_e (z : ℂ):=cexp (2 * π * I*z)
private theorem p2_g (a b : ℂ) : p2_e (a + b) = p2_e a*p2_e b:=by
 rw [p2_e,mul_add,Complex.exp_add]; rfl
private theorem p2_Z (k : ℤ) : p2_e k = 1:=by
 rw [p2_e,mul_comm _ (k : ℂ),Complex.exp_int_mul_two_pi_mul_I]
private theorem p2_p (z : ℂ) (k : ℤ) : p2_e (z + k) = p2_e z:=by rw [p2_g,p2_Z,mul_one]
open Complex in
private theorem p2_x (z) : ‖p2_e z‖ = Real.exp (-2*Real.pi*z.im):=by
 rw [p2_e,norm_exp]; congr 1; simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,re_ofNat,
  im_ofNat]; ring1
open Complex in
private theorem p2_ec (z) : p2_J (p2_e z) = p2_e (-p2_J z):=by
 simp only [p2_e,p2_J,← exp_conj,map_mul,map_ofNat,conj_ofReal,conj_I,mul_neg,neg_mul]
open Complex Real in
private theorem p2_P (k : ℤ) : p2_e (k/3) = p2_w^(k % 3).toNat:=by
 set r:=(k % 3).toNat
 have d : (k : ℂ) = 3*(k/3 : ℤ) + r:=by exact_mod_cast (by omega : k = _)
 rw [show (k : ℂ)/3 = r/3 + (k/3 : ℤ) by linear_combination d/3,p2_p,p2_e,
  show 2*(π : ℂ)*I*(r/3) = r*((π - π / 3 : ℝ)*I) by push_cast; ring1,
  Complex.exp_nat_mul,exp_mul_I,← ofReal_cos,← ofReal_sin]
 rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with e | e | e <;> rw [e] <;>
  simp only [p2_w,omegaComplex,pow_zero,pow_one,Real.cos_pi_sub,Real.sin_pi_sub,
   Real.cos_pi_div_three,Real.sin_pi_div_three] <;> push_cast <;> ring1
private noncomputable def p2_z (x : ℝ × ℝ):=(x.1 : ℂ) + x.2*p2_w
private def p2_Q (x : ℝ × ℝ):=x.1^2 - x.1*x.2 + x.2^2
open Complex in
private theorem p2_qs (x) : ‖p2_z x‖ ^ 2 = p2_Q x:=by
 rw [← normSq_eq_norm_sq,normSq_apply]; simp only [p2_z,p2_Q,add_re,add_im,mul_re,mul_im,
  ofReal_re,ofReal_im,p2_O.1,p2_O.2,zero_mul,sub_zero,zero_add]
 linear_combination x.2^2/4*Real.mul_self_sqrt three_pos.le
private theorem p2_y (x) : ‖p2_C x‖ ^ 2 = p2_N x:=by
 simpa only [p2_z,p2_Q,p2_C,eisensteinToComplex,p2_w,p2_N,eisensteinNorm,Complex.ofReal_intCast,
  Int.cast_sub,
  Int.cast_add,Int.cast_mul,Int.cast_pow] using p2_qs (x.1,x.2)
private theorem p2_0 (x y) : p2_C (p2_M x y) = p2_C x*p2_C y:=by
 have h : omegaComplex^2 = -omegaComplex - 1:=p2_k
 unfold p2_C eisensteinToComplex p2_M eisensteinMul; push_cast; linear_combination -x.2*y.2*h
private theorem p2_nm (x y) : p2_N (p2_M x y) = p2_N x*p2_N y:=by
 dsimp only [p2_N,eisensteinNorm,p2_M,eisensteinMul]; ring1
private theorem p2_c00 : p2_C (0,0) = 0:=by unfold p2_C eisensteinToComplex; push_cast; ring1
private theorem p2_c01 : p2_C (0,1) = p2_w:=by
 unfold p2_C eisensteinToComplex p2_w; push_cast; ring1
private theorem p2_wn : ‖p2_w‖ = 1:=(sq_eq_one_iff.mp (p2_c01 ▸ (p2_y (0,1)).trans
 Int.cast_one)).resolve_right fun e => by linarith [norm_nonneg p2_w]
private theorem p2_zl (a b : ℝ) : ‖p2_z (a,b)‖ ≤ |a| + |b| :=
 (norm_add_le _ _).trans_eq
  (by simp only [norm_mul,p2_wn,mul_one,Complex.norm_real,Real.norm_eq_abs])
private theorem p2_G : p2_a 0 = 0:=heckeCoeff7_multiplicative.2.2.1
private theorem p2_Y : p2_a 1 = 1:=heckeCoeff7_multiplicative.2.2.2.1
private theorem p2_H {n} : n % 3 ≠ 1 → p2_a n = 0:=heckeCoeff7_multiplicative.2.2.2.2.2.2.1 n
private theorem p2_cp {n : ℕ} (h3 : ¬ 3 ∣ n) (h7 : ¬ 7 ∣ n) : n.Coprime 189 :=
 ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right 3).mul_right
  (split_prime_seven_factors.1.1.coprime_iff_not_dvd.mpr h7).symm
private noncomputable def p2_r (u : ℤ):=p2_C (eps7Int u)
private theorem p2_j (u) : p2_r (u % 7) = p2_r u:=by rw [p2_r,eps7Int,Int.emod_emod]; rfl
private theorem p2_2 (u k) : p2_r (u + 7*k) = p2_r u:=by
 rw [← p2_j,Int.add_mul_emod_self_left,p2_j]
private theorem p2_l : p2_r 0 = 0 ∧ p2_r 1 = 1 ∧ p2_r 2 = p2_w ∧ p2_r 3 = p2_w^2 ∧
  p2_r 4 = p2_w^2 ∧ p2_r 5 = p2_w ∧ p2_r 6 = 1:=by
 simp only [p2_r,eps7Int,p2_C,eisensteinToComplex,show omegaComplex = p2_w from rfl,p2_k]
 norm_num; ring1
private theorem p2_u {u : ℤ} (h3 : u % 3 ≠ 0) : eps7 u = p2_r u:=by
 unfold eps7 p2_r; if h7 : u % 7 = 0 then
  rw [if_neg fun g => by
   obtain ⟨k,e⟩:=Int.dvd_gcd (Int.dvd_of_emod_eq_zero h7) ⟨27,rfl⟩
   change u.gcd 189 = 7*k at e; omega,eps7Int,if_pos h7]; exact p2_c00.symm
 else exact if_pos (p2_cp (fun h => h3 (Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr h)))
  fun h => h7 (Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr h)))
private theorem p2_3 (a b) : p2_r (a*b) = p2_r a*p2_r b:=by
 let f (x : ℤ):=x + 7*(1 - (x % 3)^2); have n (x) : f x % 3 ≠ 0:=by
  dsimp only [f]; rw [sq,Int.add_emod,Int.mul_emod,Int.sub_emod,Int.mul_emod (x % 3),
   Int.emod_emod]
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h <;> (rw [h]; omega)
 have q (x) : p2_r x = eps7 (f x):=(p2_2 x _).symm.trans (p2_u (n x)).symm
 rw [q a,q b,← eps7_cubic_dirichlet_char.1.1.2.2.1,p2_u fun h => by
   have:=n a; have:=n b; rw [Int.mul_emod] at h
   rcases (by omega : f a % 3 = 1 ∨ f a % 3 = 2) with e | e <;> (rw [e] at h; omega),
  ← p2_j,← p2_j (f a*_),Int.mul_emod,Int.mul_emod (f a),Int.add_mul_emod_self_left,
  Int.add_mul_emod_self_left]
private theorem p2_rn (u) : p2_r (-u) = p2_r u:=by
 rw [← neg_one_mul,p2_3,← p2_j (-1),show (-1 : ℤ) % 7 = 6 from rfl,p2_l.2.2.2.2.2.2,one_mul]
private theorem p2_ra {u} (h : u % 7 ≠ 0) : ‖p2_r u‖ = 1:=by
 rw [← p2_j]; rcases (by omega : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 3 ∨ u % 7 = 4 ∨ u % 7 = 5 ∨
  u % 7 = 6) with e | e | e | e | e | e <;>
  simp only [e,p2_l,norm_one,norm_pow,p2_wn,one_pow]
private theorem p2_rl (u) : ‖p2_r u‖ ≤ 1 :=
 if h : u % 7 = 0 then by rw [← p2_j,h,p2_l.1,norm_zero]; exact zero_le_one else (p2_ra h).le
private theorem p2_s7 {k : ℤ} (hk : k % 7 ≠ 0) (F : ℤ → ℂ) :
  (∑ i : Fin 6,F (k*(i.1+1) % 7)) = ∑ i : Fin 6,F (i.1+1):=by
 conv_lhs => arg 2; ext; rw [Int.mul_emod,← Int.emod_emod k,← Int.mul_emod]
 rw [Fin.sum_univ_six,Fin.sum_univ_six]; let S:=F 1+F 2+F 3+F 4+F 5+F 6; change _ = S
 rcases (by omega : k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨ k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6)
  with h | h | h | h | h | h <;> rw [h]
 · rfl
 · exact (by ring1 : F 2+F 4+F 6+F 1+F 3+F 5 = S)
 · exact (by ring1 : F 3+F 6+F 2+F 5+F 1+F 4 = S)
 · exact (by ring1 : F 4+F 1+F 5+F 2+F 6+F 3 = S)
 · exact (by ring1 : F 5+F 3+F 1+F 6+F 4+F 2 = S)
 · exact (by ring1 : F 6+F 5+F 4+F 3+F 2+F 1 = S)
private noncomputable def p2_h := ∑ i : Fin 6,p2_r (i.1 + 1)*p2_e ((i.1 + 1 : ℤ)/7)
private noncomputable def p2_c:=p2_h/p2_C (-2,-3)
private theorem p2_vn : p2_C (-2,-3) ≠ 0:=fun h => by
 have e:=p2_y (-2,-3); rw [h,norm_zero] at e; norm_num [p2_N,eisensteinNorm] at e
open Finset Complex Real in
private theorem p2_gp : p2_h*p2_J p2_h = 7 ∧ ‖p2_c‖ = 1 ∧ 3/2 < ‖1 - p2_c‖ := by
 set x:=p2_e (1/7); set a:=2 * π / 7; have ha : a = 2 * π / 7:=rfl
 let c (n : ℕ):=Real.cos (n*a); have A (n : ℕ) : p2_e (n/7) = x^n:=by
  dsimp [x,p2_e]; rw [← Complex.exp_nat_mul]; exact congrArg cexp (by ring1)
 have B : x^7 = 1:=by
  rw [← A 7,Nat.cast_ofNat,div_self (OfNat.ofNat_ne_zero 7)]; exact Int.cast_one (R:=ℂ) ▸ p2_Z 1
 have C : ∑ n ∈ range 7,x^n = 0:=(mul_eq_zero.mp (by rw [mul_geom_sum,B,sub_self] :
  (x-1)*_ = 0)).resolve_left (sub_ne_zero.mpr fun h => (Real.sin_pos_of_pos_of_lt_pi
   (div_pos two_pi_pos (p2_rp 7)) (by linarith [pi_pos] : a < π)).ne' (by
   simpa only [show x = cexp (a*I) from congrArg cexp (by dsimp [a]; push_cast; ring1),
    exp_ofReal_mul_I_im,one_im] using congrArg im h))
 simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] at C
 have D : p2_h = x^1 + x^6 + p2_w*(x^2 + x^5) + (-p2_w - 1)*(x^3 + x^4):=by
  rw [p2_h,Fin.sum_univ_six]; change p2_r 1*p2_e ((1 : ℕ)/7)+p2_r 2*p2_e ((2 : ℕ)/7) +
   p2_r 3*p2_e ((3 : ℕ)/7)+p2_r 4*p2_e ((4 : ℕ)/7)+p2_r 5*p2_e ((5 : ℕ)/7) +
   p2_r 6*p2_e ((6 : ℕ)/7) = _; simp only [p2_l,p2_k,A]; ring1
 have E (n) (h : n ≤ 7) : p2_J (x^n) = x^(7 - n):=by
  rw [← A,← A,p2_ec,← p2_p _ 1]; congr 1
  simp only [p2_J,Nat.cast_sub h,map_div₀,map_natCast,map_ofNat]; push_cast; ring1
 have F : p2_h*p2_J p2_h = 7:=by
  have G:=congrArg p2_J D; simp only [map_add,map_mul,map_neg,map_sub,map_one,p2_cw,p2_k,
   E 1 (by omega),E 2 (by omega),E 3 (by omega),E 4 (by omega),E 5 (by omega),E 6 (by omega)]
   at G; rw [G]; nth_rw 1 [D]; linear_combination -(x^2+x^5-(x^3+x^4))^2*p2_k +
    (x^5-x^4-2*x^2-x+6)*B-C
 have N (n : ℕ) (h : n ≤ 7) : x^n + x^(7 - n) = (2*c n : ℝ):=by
  rw [← E n h,p2_J,add_conj,← A,p2_e,show 2*(π : ℂ)*I*(n/7) = ((n*a : ℝ) : ℂ)*I by
   dsimp [a]; push_cast; ring1,exp_ofReal_mul_I_re]
 have cr:=congrArg re (show 1 + (x^1 + x^6) + (x^2 + x^5) + (x^3 + x^4) = 0 by
  linear_combination C)
 simp only [N 1 (by omega),N 2 (by omega),N 3 (by omega),add_re,ofReal_re,one_re,zero_re]
  at D cr
 have v7 : ‖p2_C (-2,-3)‖ ^ 2 = 7:=p2_y (-2,-3)
 have fn:=F; rw [p2_J,mul_conj,normSq_eq_norm_sq] at fn
 have M : ‖p2_c‖ = 1:=(sq_eq_one_iff.mp (by rw [p2_c,norm_div,div_pow,
  (by exact_mod_cast fn : ‖p2_h‖ ^ 2 = 7),v7]; norm_num)).resolve_right fun _ =>
  by linarith [norm_nonneg p2_c]
 have O (u y) (q : 0 ≤ u ∧ u < y ∧ y ≤ π) :=
  strictAntiOn_cos ⟨q.1,q.2.1.le.trans q.2.2⟩ ⟨q.1.trans q.2.1.le,q.2.2⟩ q.2.1
 have ap:=div_pos two_pi_pos (p2_rp 7)
 have P : 1/2 < c 1:=by
  dsimp only [c]; rw [← Real.cos_pi_div_three,Nat.cast_one,one_mul]
  exact O a (π / 3) ⟨ap.le,by linarith [pi_pos],by linarith [pi_pos]⟩
 have Q : c 3 < c 2:=by
  dsimp only [c]; push_cast
  exact O (2*a) (3*a) ⟨mul_nonneg zero_le_two ap.le,by linarith,by linarith [pi_pos]⟩
 have e:=congrArg re (show p2_c*(7 : ℝ) = p2_h*p2_J (p2_C (-2,-3)) by
  rw [p2_c,div_mul_eq_mul_div,eq_comm,eq_div_iff p2_vn,mul_assoc,mul_comm _ (p2_C _),p2_J,
   mul_conj,normSq_eq_norm_sq,v7,ofReal_ofNat])
 rw [mul_comm p2_c,re_ofReal_mul,D] at e
 simp only [p2_J,p2_C,eisensteinToComplex,show omegaComplex = p2_w from rfl,Int.cast_neg,
  Int.cast_ofNat,map_add,map_mul,map_neg,map_ofNat,mul_re,mul_im,add_re,add_im,sub_re,
  sub_im,neg_re,neg_im,one_re,one_im,conj_re,conj_im,ofReal_re,ofReal_im,re_ofNat,
  im_ofNat,p2_O.1,p2_O.2] at e
 have r : 7*p2_c.re = -c 1 - 4*c 2 + 5*c 3:=by
  linear_combination e+(-3*c 2+3*c 3)/2*mul_self_sqrt three_pos.le
 have n1 : ‖1 - p2_c‖ ^ 2 = 2 - 2*p2_c.re:=by
  have q : p2_c.re*p2_c.re+p2_c.im*p2_c.im = 1:=by
   rw [← normSq_apply,normSq_eq_norm_sq,M,one_pow]
  rw [← normSq_eq_norm_sq,normSq_apply]; simp only [sub_re,sub_im,one_re,one_im,zero_sub]
  linear_combination q
 exact ⟨F,M,lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)⟩
open Finset Complex in
private theorem p2_g1 (k : ℤ) : p2_r k = p2_h/7 *
  ∑ i : Fin 6,p2_J (p2_r (i.1+1))*p2_e ((k*(i.1+1) : ℤ)/7):=by
 suffices (∑ i : Fin 6,p2_J (p2_r (i.1 + 1))*p2_e ((k*(i.1 + 1) : ℤ)/7)) =
  p2_r k*p2_J p2_h by rw [this]; linear_combination -(p2_r k/7)*p2_gp.1
 if K : k % 7 = 0 then
  obtain ⟨q,rfl⟩:=Int.dvd_of_emod_eq_zero K
  rw [← p2_j,Int.mul_emod_right,p2_l.1,zero_mul,sum_congr rfl fun _ _ => by
   rw [mul_assoc,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_left₀ _ (OfNat.ofNat_ne_zero 7),p2_Z,
    mul_one],← map_sum,Fin.sum_univ_six]
  exact (congrArg _ (show p2_r 1+p2_r 2+p2_r 3+p2_r 4+p2_r 5+p2_r 6 = 0 by
   simp only [p2_l,p2_k]; ring1)).trans (map_zero _)
 else
  rw [p2_h,map_sum,← p2_s7 (k := -k) (by omega) fun z => p2_J (p2_r z*p2_e (z/7)),mul_sum]
  refine sum_congr rfl fun i _ => ?_; set y := -k*(i.1+1 : ℤ)
  rw [map_mul,p2_ec,p2_j,show p2_r y = p2_r (k*(i.1+1)) by rw [← p2_rn]; congr 1; ring1,
   p2_3,map_mul,← mul_assoc,← mul_assoc,p2_J,mul_conj,normSq_eq_norm_sq,p2_ra K,
   ← p2_p _ (y/7),one_pow,ofReal_one,one_mul]; congr 2; simp only [map_div₀,map_intCast,
   map_ofNat]; push_cast; linear_combination -((by dsimp [y]; push_cast; ring1 :
   -(y : ℂ) = k*(i.1+1))+(by exact_mod_cast (Int.mul_ediv_add_emod y 7).symm :
   (y : ℂ) = 7*(y/7 : ℤ)+(y % 7 : ℤ)))/7
open Finset in
private noncomputable def p2_D (n : ℕ) :=
 (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter fun p => p2_N (1 + 3*p.1,3*p.2) = n
private theorem p2_bx {x} {n : ℕ} (h : p2_N x = n) : |x.1| ≤ n ∧ |x.2| ≤ n:=by
 have s (a b : ℤ) (e : a^2 - a*b + b^2 = n) : |a| ≤ n:=by
  have h:=sq_lt_sq.mp (show a^2 < (n+1 : ℤ)^2 by
   linarith [sq_nonneg (a-2*b),sq_nonneg (n : ℤ)])
  rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ n+1),abs_lt] at h; rw [abs_le]; omega
 exact ⟨s x.1 x.2 h,s x.2 x.1 (by dsimp [p2_N,eisensteinNorm] at h; linear_combination h)⟩
private theorem p2_m (n p) : p ∈ p2_D n ↔ p2_N (1 + 3*p.1,3*p.2) = n :=
 ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
  ⟨by have:=p2_bx h; simp only [abs_le,Finset.mem_product,Finset.mem_Icc] at this ⊢; omega,h⟩⟩
private theorem p2_n3 (p : ℤ × ℤ) : p2_N (1 + 3*p.1,3*p.2) % 3 = 1:=by
 rw [show p2_N (1 + 3*p.1,3*p.2) = 1 + 3*(2*p.1 + 3*p.1^2 - p.2 - 3*p.1*p.2 +
  3*p.2^2) by dsimp [p2_N,eisensteinNorm]; ring1]; omega
private def p2_u6 : Fin 6 → ℤ × ℤ
 | 0 => (1,0) | 1 => (-1,0) | 2 => (0,1) | 3 => (0,-1) | 4 => (-1,-1) | 5 => (1,1)
private theorem p2_uN (i) : p2_N (p2_u6 i) = 1:=match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl
private def p2_uC (x : ℤ × ℤ) : Fin 6:=if x.2 % 3 = 0 then if x.1 % 3 = 1 then 0 else 1
 else if x.2 % 3 = 1 then if x.1 % 3 = 0 then 2 else 5 else if x.1 % 3 = 0 then 3 else 4
private def p2_ug (i) (x):=p2_M (eisensteinConj (p2_u6 i)) x
private def p2_uD (x : ℤ × ℤ) : Fin 6 × ℤ × ℤ :=
 (p2_uC x,((p2_ug (p2_uC x) x).1 - 1)/3,(p2_ug (p2_uC x) x).2/3)
private theorem p2_uR (x) (P : p2_N x % 3 = 1) :
  p2_M (p2_u6 (p2_uC x)) (1+3*(p2_uD x).2.1,3*(p2_uD x).2.2) = x:=by
 have hm : (p2_ug (p2_uC x) x).1 % 3 = 1 ∧ (p2_ug (p2_uC x) x).2 % 3 = 0:=by
  dsimp only [p2_N,eisensteinNorm,p2_uC] at P ⊢
  rw [sq,sq,Int.add_emod,Int.sub_emod,Int.mul_emod,Int.mul_emod x.1,Int.mul_emod x.2] at P
  rcases (by omega : x.1 % 3 = 0 ∨ x.1 % 3 = 1 ∨ x.1 % 3 = 2) with a | a | a <;>
   rcases (by omega : x.2 % 3 = 0 ∨ x.2 % 3 = 1 ∨ x.2 % 3 = 2) with b | b | b <;> rw [a,b] at P ⊢
  all_goals first | omega | (dsimp [p2_ug,p2_u6,p2_M,eisensteinConj,eisensteinMul]; omega)
 rw [show (1 + 3*(p2_uD x).2.1,3*(p2_uD x).2.2) = p2_ug (p2_uC x) x by
  ext <;> dsimp only [p2_uD] <;> omega]
 match p2_uC x with
 | 0 | 1 | 2 | 3 | 4 | 5 =>
  ext <;> dsimp only [p2_ug,p2_u6,p2_M,eisensteinConj,eisensteinMul] <;> ring1
private theorem p2_uL (i p) : p2_uD (p2_M (p2_u6 i) (1 + 3*p.1,3*p.2)) = (i,p):=by
 have ec : p2_uC (p2_M (p2_u6 i) (1 + 3*p.1,3*p.2)) = i:=by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
   dsimp only [p2_uC,p2_u6,p2_M,eisensteinMul]
   repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
 refine Prod.ext ec ?_; dsimp only [p2_uD]; rw [ec]
 match i with
 | 0 | 1 | 2 | 3 | 4 | 5 =>
  ext <;> dsimp only [p2_ug,p2_u6,p2_M,eisensteinConj,eisensteinMul] <;> omega
open Finset in
private theorem p2_cr {n} (Q : 1 ≤ n) :
  p2_a n = ∑ p ∈ p2_D n,p2_r (1+3*p.1+6*p.2)*p2_C (1+3*p.1,3*p.2):=by
 if O : n % 3 = 1 then
  have K:=heckeChar7_cm_curve_character; have L:=(heckeCoeff7_multiplicative.1.2 n Q).symm
  rw [← sum_nbij' (fun q : Fin 6 × ℤ × ℤ => p2_M (p2_u6 q.1) (1+3*q.2.1,3*q.2.2)) p2_uD
   (fun q h => mem_filter.mpr (by
    have e : p2_N (p2_M (p2_u6 q.1) (1+3*q.2.1,3*q.2.2)) = n:=by
     rw [p2_nm,p2_uN,one_mul,(p2_m n q.2).mp (mem_product.mp h).2]
    exact ⟨by simpa only [mem_product,mem_Icc,abs_le] using p2_bx e,e⟩))
   (fun x h => mem_product.mpr ⟨mem_univ _,(p2_m n _).mpr (by
    have e : p2_N x = n:=(mem_filter.mp h).2
    have f:=congrArg p2_N (p2_uR x (by omega)); rwa [p2_nm,p2_uN,one_mul,e] at f)⟩)
   (fun ⟨i,p⟩ _ => p2_uL i p)
   (fun x h => p2_uR x (by have : p2_N x = n:=(mem_filter.mp h).2; omega))
   (fun q _ => show p2_r (1+3*q.2.1+6*q.2.2)*p2_C (1+3*q.2.1,3*q.2.2) = _ by
    rw [show p2_M = eisensteinMul from rfl,K.2.2.1,K.2.2.2.1 _ (p2_uN q.1),one_mul]
    unfold heckeChar7 heckeChar7Int; dsimp only; rw [show 2*(3*q.2.2) = 6*q.2.2 by ring1]
    if R : (1+3*q.2.1+6*q.2.2) % 7 = 0 then
     rw [if_pos (Or.inr R),p2_r,eps7Int,if_pos R,p2_c00,zero_mul]; exact p2_c00.symm
    else rw [if_neg (by omega),if_pos (by omega)]; exact (p2_0 _ _).symm),sum_product] at L
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at L
  exact (mul_left_cancel₀ (OfNat.ofNat_ne_zero (R:=ℂ) 6) L).symm
 else rw [p2_H O,sum_eq_zero fun p h => (O (by have:=(p2_m n p).mp h ▸ p2_n3 p; omega)).elim]
open Finset in
private theorem p2_dc (n) : (p2_D n).card ≤ n.sqrt + 1:=by
 rw [← card_image_of_injOn (f:=Prod.snd) fun p hp q hq e => by
  have a:=(p2_m n p).mp hp; have b:=e ▸ (p2_m n q).mp hq
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (show (2*(1+3*p.1)-3*p.2)^2 =
   (2*(1+3*q.1)-3*p.2)^2 by
    dsimp only [p2_N,eisensteinNorm] at a b; linear_combination 4*a-4*b)).elim
   (fun _ => Prod.ext (by omega) e) fun _ => by omega]
 have s:=card_le_card (t:=Icc (-(n.sqrt/2 : ℕ) : ℤ) (n.sqrt/2 : ℕ)) fun _ b => by
  rcases mem_image.mp b with ⟨p,h,rfl⟩; have a:=(p2_m n p).mp h
  have e : (2*(1+3*p.1)-3*p.2)^2+27*p.2^2 = 4*n:=by
   dsimp only [p2_N,eisensteinNorm] at a; linear_combination 4*a
  have : 2*p.2.natAbs ≤ n.sqrt:=Nat.le_sqrt.mpr (Int.ofNat_le.mp (by
   rw [show ((2*p.2.natAbs*(2*p.2.natAbs) : ℕ) : ℤ) = 4*p.2^2 by
    rw [← Int.natAbs_sq]; push_cast; ring1]
   linarith [sq_nonneg (2*(1+3*p.1)-3*p.2),sq_nonneg p.2]))
  rw [mem_Icc,← abs_le,← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (by omega : p.2.natAbs ≤ _)
 rw [Int.card_Icc] at s; omega
open Finset Real in
private theorem p2_t (n) : ‖p2_a n‖ ≤ 2*n:=by
 rcases n.eq_zero_or_pos with rfl | p
 · rw [p2_G,norm_zero,Nat.cast_zero,mul_zero]
 · rw [p2_cr p]; refine (norm_sum_le_of_le (p2_D n) (n:=fun _=>Real.sqrt n) fun q h => ?_).trans ?_
   · rw [norm_mul,← sqrt_sq (norm_nonneg (p2_C _)),p2_y,(p2_m n q).mp h,Int.cast_natCast]
     exact mul_le_of_le_one_left (sqrt_nonneg _) (p2_rl _)
   · rw [sum_const,nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right (by
      linarith [show ((p2_D n).card : ℝ) ≤ n.sqrt+1 by exact_mod_cast p2_dc n,
       le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast n.sqrt_le : (n.sqrt : ℝ)^2 ≤ n),
       le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast p : (1 : ℝ)^2 ≤ n)] :
       ((p2_D n).card : ℝ) ≤ 2*Real.sqrt n)
      (sqrt_nonneg n)).trans_eq
      (by rw [mul_assoc,mul_self_sqrt n.cast_nonneg])
open Complex Real in
private theorem p2_1 (n : ℕ) (t : ℂ) : ‖cexp (2 * π * I*n*t)‖ = rexp (-(2 * π * t.im)*n):=by
 have h:=p2_x (n*t); rw [p2_e,← mul_assoc,← ofReal_natCast,im_ofReal_mul] at h
 exact h.trans (congrArg rexp (by ring1))
private theorem p2_6 {c} (h : 0 < c) (k) : Summable fun n : ℕ => (n : ℝ)^k*Real.exp (-c*n) :=
 (Real.summable_pow_mul_exp_neg_nat_mul k h).congr fun n =>
  congrArg ((n : ℝ)^k*Real.exp ·) (by ring1)
open Complex Real in
private theorem p2_fh {a : ℕ → ℂ} (h : ∀ n : ℕ,‖a n‖ ≤ 2*n) :
  HasFourierExpansion (fun t => ∑' n : ℕ,a n*cexp (2 * π * I*n*t)) a:=fun t ht =>
 (Summable.of_norm_bounded ((p2_6 (mul_pos two_pi_pos ht) 1).mul_left 2) fun n => by
  rw [norm_mul,p2_1,pow_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (Real.exp_nonneg _)).hasSum
private theorem p2_K : HasFourierExpansion p2_f p2_a:=p2_fh p2_t
private theorem p2_cf : HasFourierExpansion p2_F heckeCoeff7Conj :=
 p2_fh fun n => RingHomIsometric.norm_map.trans_le (p2_t n)
open Real in
private theorem p2_s1 {c : ℝ} (E : 0 < c) (v : ℝ) :
  Summable fun k : ℤ => (|(k : ℝ)+v| + 1)*exp (-c*(k+v)^2):=by
 have A (s : ℝ):=mul_nonneg (add_nonneg (abs_nonneg s) zero_le_one) (exp_nonneg (-c*s^2))
 have C:=((p2_6 (half_pos E) 1).add (p2_6 (half_pos E) 0)).mul_left ((|v| + 1)*exp (c*v^2))
 have D (n : ℕ) (s : ℝ) (e : |s| = n) : (|s + v| + 1)*exp (-c*(s + v)^2) ≤ (|v| + 1) *
   exp (c*v^2)*((n : ℝ)^1*exp (-(c/2)*n)+(n : ℝ)^0*exp (-(c/2)*n)):=by
  rw [pow_one,pow_zero,one_mul,← add_one_mul,mul_mul_mul_comm,← exp_add]
  refine mul_le_mul (by linarith [abs_add_le s v,mul_nonneg (abs_nonneg v) n.cast_nonneg])
   (exp_le_exp.mpr (by
    have : (n : ℝ) ≤ s^2:=by rw [← sq_abs s,e,sq]; exact_mod_cast n.le_mul_self
    linarith [mul_nonneg E.le (sq_nonneg (s+2*v)),mul_le_mul_of_nonneg_left this E.le]))
   (exp_nonneg _) (mul_nonneg (add_nonneg (abs_nonneg v) zero_le_one) n.cast_add_one_pos.le)
 exact summable_int_iff_summable_nat_and_neg.mpr
  ⟨.of_nonneg_of_le (fun _ => A _) (fun n => D n (n : ℤ) (by rw [Int.cast_natCast,Nat.abs_cast])) C,
   .of_nonneg_of_le (fun _ => A _) (fun n => D n (((-(n : ℤ)) : ℤ) : ℝ)
    (by rw [Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast])) C⟩
open Real in
private theorem p2_sp {a b} (F : 0 < a) (G : 0 < b) (u : ℝ × ℝ) : Summable fun p : ℤ × ℤ =>
  (|(p.1 : ℝ)+u.1| + |(p.2 : ℝ)+u.2|)*exp (-a*(p.1+u.1)^2 + -b*(p.2+u.2)^2) :=
 ((p2_s1 F u.1).mul_of_nonneg (p2_s1 G u.2)
  (fun k => mul_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (exp_nonneg _))
  fun k => mul_nonneg (add_nonneg (abs_nonneg _) zero_le_one) (exp_nonneg _)).of_nonneg_of_le
  (fun _ => mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (exp_nonneg _)) fun p => by
   rw [exp_add,mul_mul_mul_comm]; exact mul_le_mul_of_nonneg_right
    (by linarith [mul_nonneg (abs_nonneg ((p.1 : ℝ)+u.1)) (abs_nonneg ((p.2 : ℝ)+u.2))])
    (mul_nonneg (exp_nonneg _) (exp_nonneg _))
open Real in
private theorem p2_4 {c} (h : 0 < c) (u : ℝ × ℝ) : Summable fun p : ℤ × ℤ =>
  (|(p.1 : ℝ)+u.1| + |(p.2 : ℝ)+u.2|)*exp (-c*p2_Q (p.1+u.1,p.2+u.2)) :=
 .of_nonneg_of_le (fun _ => mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (exp_nonneg _))
  (fun p => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
   dsimp [p2_Q]; linarith [mul_nonneg h.le (sq_nonneg ((p.1 : ℝ)+u.1-(p.2+u.2)))]))
   (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  (p2_sp (half_pos h) (half_pos h) u)
open Complex Real Finset in
private theorem p2_fl {t : ℂ} (ht : 0 < t.im) : p2_f t = ∑' p : ℤ × ℤ,
  p2_r (1+3*p.1+6*p.2)*p2_C (1+3*p.1,3*p.2) *
   p2_e (p2_N (1+3*p.1,3*p.2)*t):=by
 let g (p : ℤ × ℤ):=p2_r (1 + 3*p.1 + 6*p.2)*p2_C (1 + 3*p.1,3*p.2) *
  p2_e (p2_N (1+3*p.1,3*p.2)*t)
 have gs : Summable g := .of_norm_bounded
  ((p2_4 (mul_pos (mul_pos (p2_rp 18) pi_pos) ht) (1/3,0)).mul_left 3)
  fun p => by
   rw [norm_mul,norm_mul,p2_x,← ofReal_intCast,im_ofReal_mul,← mul_assoc 3,
    show -2 * π * (_*t.im) = -(18 * π * t.im)*p2_Q (p.1+1/3,p.2+0) by
     dsimp only [p2_N,eisensteinNorm,p2_Q]; push_cast; ring1]
   refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) (p2_rl _)).trans ?_)
    (Real.exp_nonneg _)
   rw [show p2_C (1+3*p.1,3*p.2) = 3*p2_z (p.1+1/3,p.2) by
    unfold p2_C eisensteinToComplex p2_z p2_w; push_cast; ring1,norm_mul,Complex.norm_ofNat,
    add_zero]; exact mul_le_mul_of_nonneg_left (p2_zl _ _) three_pos.le
 rw [← (p2_K t ht).tsum_eq,
  ← (gs.hasSum.tsum_fiberwise fun p => (p2_N (1+3*p.1,3*p.2)).toNat).tsum_eq]
 refine (tsum_congr fun n => ?_).symm
 have i (p) : p ∈ p2_D n ↔ (p2_N (1 + 3*p.1,3*p.2)).toNat = n:=by
  have : 0 ≤ p2_N (1+3*p.1,3*p.2):=by exact_mod_cast (p2_y _ ▸ sq_nonneg _ : (0 : ℝ) ≤ _)
  rw [p2_m]; omega
 rw [← (⟨fun x => ⟨x.1,(i _).mp x.2⟩,fun x => ⟨x.1,(i _).mpr x.2⟩,fun _ => rfl,fun _ => rfl⟩ :
  ↥(p2_D n) ≃ _).tsum_eq,tsum_fintype]; change (∑ x : p2_D n,g x) = _; rw [sum_coe_sort]
 rcases n.eq_zero_or_pos with rfl | hn
 · rw [p2_G,zero_mul,sum_eq_zero fun p h => False.elim (by have:=(p2_m 0 p).mp h ▸ p2_n3 p; omega)]
 · rw [p2_cr hn,sum_mul]; exact sum_congr rfl fun p h => by
    dsimp only [g,p2_e]; rw [(p2_m n p).mp h,Int.cast_natCast,mul_assoc (2*_*_)]
private theorem p2_fc (t) : p2_F t = p2_J (p2_f (-p2_J t)):=by
 unfold p2_F heckeTheta7Conj p2_f heckeTheta7 heckeCoeff7Conj; rw [p2_J,Complex.conj_tsum]
 exact tsum_congr fun _ => by simp only [map_mul,← Complex.exp_conj,map_ofNat,Complex.conj_ofReal,
  Complex.conj_I,map_natCast,map_neg,Complex.conj_conj]; congr 2; ring1
private def p2_B (x y : ℝ × ℝ):=2*x.1*y.1 - x.1*y.2 - x.2*y.1 + 2*x.2*y.2
private noncomputable def p2_d : ℝ × ℝ:=(1/3,2/3)
private noncomputable def p2_i (u v : ℝ × ℝ) (t : ℂ) (p : ℤ × ℤ):=p2_z (p.1 + u.1,p.2 + u.2) *
 p2_e (t*p2_Q (p.1 + u.1,p.2 + u.2) + p2_B (p.1 + u.1/2,p.2 + u.2/2) v)
private noncomputable def p2_b (u v) (t) := ∑' p,p2_i u v t p
open Complex Real in
private theorem p2_U (u v) {t} (h : 0 < t.im) : Summable (p2_i u v t) :=
 .of_norm_bounded (p2_4 (mul_pos two_pi_pos h) u) fun p => by
  rw [p2_i,norm_mul,p2_x,add_im,ofReal_im,add_zero,mul_comm t,im_ofReal_mul,
   show -2 * π * (p2_Q _*t.im) = -(2 * π * t.im)*p2_Q _ by ring1]
  exact mul_le_mul_of_nonneg_right (p2_zl _ _) (Real.exp_nonneg _)
private theorem p2_sv (u v w) (hw : ∀ p : ℤ × ℤ,∃ k : ℤ,p2_B (p.1,p.2) w = k) (t) :
  p2_b u (v+w) t = p2_e ((p2_B u w : ℂ)/2)*p2_b u v t:=by
 rw [p2_b,p2_b,← tsum_mul_left]; refine tsum_congr fun p => ?_; obtain ⟨k,e⟩:=hw p
 have c : (p2_B (p.1,p.2) w : ℂ) = k:=e ▸ Complex.ofReal_intCast k
 rw [p2_i,p2_i,mul_left_comm,← p2_g,← p2_p _ (-k)]; congr 2
 dsimp [p2_B] at c ⊢; push_cast at c ⊢; linear_combination c
private theorem p2_T (u v) (k : ℤ) (t) : p2_b u v (t + k) = p2_b u (v + (k : ℝ) • u) t :=
 tsum_congr fun p => by
  rw [p2_i,p2_i,← p2_p _ (-(k*(p.1^2-p.1*p.2+p.2^2)))]; congr 2
  dsimp [p2_Q,p2_B]; push_cast; ring1
private theorem p2_V {z : ℂ} (h : 0 < z.im) : z ≠ 0:=fun e => h.ne' (e ▸ Complex.zero_im)
private theorem p2_ui {z : ℂ} (h : 0 < z.im) : 0 < (-1/z).im:=by
 rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
 exact div_pos h (Complex.normSq_pos.mpr (p2_V h))
private theorem p2_L {X Y} {f : X × Y → ℂ} (h : Summable f) : (∑' p,f p) = ∑' a,∑' b,f (a,b) :=
 h.tsum_prod' fun _ => h.comp_injective fun _ _ e => (Prod.mk.inj e).2
open Complex Real in
private theorem p2_jt (q r z y : ℂ) (h : 0 < y.im) : q*jacobiTheta₂' z y + r*jacobiTheta₂ z y =
  ∑' n : ℤ,(q*(2 * π * I)*n+r)*cexp (2 * π * I*n*z + π * I*n^2*y):=by
 rw [jacobiTheta₂',jacobiTheta₂,← tsum_mul_left,← tsum_mul_left,
  ← (((summable_jacobiTheta₂'_term_iff z y).mpr h).mul_left q).tsum_add
   (((summable_jacobiTheta₂_term_iff z y).mpr h).mul_left r)]
 exact tsum_congr fun _ => by dsimp only [jacobiTheta₂'_term,jacobiTheta₂_term]; ring1
open Complex Real in
private theorem p2_js (a w c) {T : ℂ} (hT : 0 < T.im) :
  (∑' n : ℤ,(n+a+c)*p2_e (T/2*(n+a)^2+n*w)) = 1/(-I*T)^(1/2 : ℂ) *
   ∑' m : ℤ,((m-w)/T+c)*p2_e (a*(m-w)-(m-w)^2/(2*T)):=by
 have ti:=mul_inv_cancel₀ (p2_V hT); set p : ℂ:=2 * π * I
 have p0 : p ≠ 0:=mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_pos.ne')) I_ne_zero
 set z:=T*a + w; set P:=p2_e (T/2*a^2); set Q:=cexp (-π * I*z^2/T)
 refine (show _ = P*(p⁻¹ * jacobiTheta₂' z T + (a + c)*jacobiTheta₂ z T) by
  rw [p2_jt _ _ _ _ hT,← tsum_mul_left]; refine tsum_congr fun n => ?_
  change _ = P*((p⁻¹ * p*n+(a+c))*cexp (p*n*z + π * I*n^2*T))
  rw [inv_mul_cancel₀ p0,one_mul]; dsimp only [P,p2_e,z]
  rw [mul_left_comm (cexp _),← Complex.exp_add]
  exact congrArg₂ (· * cexp ·) (by ring1) (by dsimp only [p]; ring1)).trans ?_
 rw [jacobiTheta₂'_functional_equation z T,jacobiTheta₂_functional_equation z T]
 refine (show _ = 1/(-I*T)^(1/2 : ℂ)*(P*Q*((p*T)⁻¹ *
   jacobiTheta₂' (z/T) (-1/T)+(c-w/T)*jacobiTheta₂ (z/T) (-1/T))) by
  set s:=1/(-I*T)^(1/2 : ℂ)
  set A:=jacobiTheta₂' (z/T) (-1/T); set B:=jacobiTheta₂ (z/T) (-1/T)
  change P*(p⁻¹ * (s*Q/T*(A-p*z*B))+(a+c)*(s*Q*B)) = _
  dsimp only [z]; simp only [div_eq_mul_inv,mul_inv]
  linear_combination -s*P*Q*B*(T⁻¹ * (T*a+w)*mul_inv_cancel₀ p0+a*ti)).trans
  (congrArg _ ?_)
 rw [p2_jt _ _ _ _ (p2_ui hT),← tsum_mul_left]; refine tsum_congr fun m => ?_
 change P*Q*(((p*T)⁻¹ * p*m + (c - w/T))*cexp (p*m*_ + _)) = _
 rw [mul_inv,mul_right_comm p⁻¹,inv_mul_cancel₀ p0,one_mul]; dsimp only [P,Q,p2_e]
 rw [mul_comm (cexp _),← Complex.exp_add,mul_left_comm (cexp _),← Complex.exp_add]
 refine congrArg₂ (· * cexp ·) (by simp only [div_eq_mul_inv]; ring1) ?_
 dsimp only [p,z]; simp only [div_eq_mul_inv,mul_inv]
 linear_combination (-π * I*a^2*T - 2 * π * I*a*w + 2 * π * I*a*m)*ti
open Complex Real in
private theorem p2_9c {t : ℂ} (tn : t ≠ 0) : 1/(-I*(2*(-1/t)))^(1/2 : ℂ) *
  (1/(-I*((3/2 : ℂ)*(-1/t)))^(1/2 : ℂ)) = -I*t/Real.sqrt 3:=by
 set w:=I/t; have wn:=div_ne_zero I_ne_zero tn
 have f (r : ℝ) (h : 0 < r) : (r*w)^(1/2 : ℂ) = Real.sqrt r*w^(1/2 : ℂ):=by
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr h.ne') wn),log_ofReal_mul h wn,
   add_mul,Complex.exp_add,← cpow_def_of_ne_zero wn,ofReal_log h.le,
   ← cpow_def_of_ne_zero (ofReal_ne_zero.mpr h.ne'),
   show (1/2 : ℂ) = (1/2 : ℝ) by push_cast; rfl,← ofReal_cpow h.le,sqrt_eq_rpow]
 rw [one_div_mul_one_div,show -I*(2*(-1/t)) = (2 : ℝ)*w by push_cast; ring1,
  show -I*((3/2 : ℂ)*(-1/t)) = (3/2 : ℝ)*w by push_cast; ring1,f 2 two_pos,
  f _ (div_pos three_pos two_pos),mul_mul_mul_comm,← cpow_add _ _ wn,← ofReal_mul,
  ← sqrt_mul two_pos.le,
  add_halves,cpow_one,show (2 : ℝ)*(3/2) = 3 by ring1,
  div_eq_div_iff (mul_ne_zero p2_s wn) p2_s,mul_assoc,mul_left_comm t,mul_div_cancel₀ _ tn]
 linear_combination (Real.sqrt 3 : ℂ)*I_sq
open Complex Real in
private theorem p2_9 (u v) {t} (hi : 0 < t.im) : t^(-2 : ℤ)*p2_b u v (-1/t) =
  I/Real.sqrt 3 * ∑ j : Fin 3,
   p2_e ((p2_B u ((j.1 : ℝ) • p2_d) : ℂ)/2)*p2_b (-v+(j.1 : ℝ) • p2_d) u t:=by
 have tn:=p2_V hi; have zi:=p2_ui hi; set Z := -1/t; set U:=2*Z
 set V:=(3/2 : ℂ)*Z; set W : ℂ:=I*Real.sqrt 3/2
 have t2 : 0 < V.im:=by
  dsimp only [V]; rw [div_mul_eq_mul_div,div_ofNat_im]; exact div_pos (p2_mi 3 zi) two_pos
 have is : I/(Real.sqrt 3 : ℂ) = I*Real.sqrt 3/3:=by
  rw [div_eq_div_iff p2_s (OfNat.ofNat_ne_zero 3)]; linear_combination -I*p2_5
 set X:=2*v.1 - v.2; set Y := -v.1 + 2*v.2; set O:=u.1/2*X + u.2/2*Y
 let H (q : ℤ × ℤ):=(-(t/2)*(q.2 - X) + W*(q.1 + u.2))*p2_e (t/4*(q.2 - X)^2 +
  (u.1*q.2-O)+V/2*(q.1+u.2)^2+(q.1+u.2)*(Y-(q.2-X)/2))
 have s1 (b : ℤ) : (∑' a,p2_i u v Z (a,b)) = 1/(-I*U)^(1/2 : ℂ) * ∑' m,H (b,m):=by
  set y : ℝ:=b+u.2; set a : ℝ:=u.1-y/2
  set P:=p2_e (V/2*(y : ℂ)^2+(u.1/2*X+(y-u.2/2)*Y))
  have u1 : U⁻¹ = -(t/2):=by dsimp [U,Z]; rw [neg_div,mul_neg,inv_neg,mul_one_div,inv_div]
  rw [tsum_congr fun n : ℤ => show _ = P*((n+(a : ℂ)+W*y) *
    p2_e (U/2*(n+(a : ℂ))^2+n*(X : ℂ))) by
    rw [mul_left_comm P,← p2_g]; unfold p2_i p2_z p2_Q p2_B p2_w omegaComplex
    dsimp only [P,W,a,y,U,V,X,Y]; push_cast
    exact congrArg₂ (· * ·) (by ring1) (congrArg p2_e (by ring1)),tsum_mul_left,
   p2_js a X (W*y) (p2_mi 2 zi),mul_left_comm P,← tsum_mul_left]
  refine congrArg _ (tsum_congr fun m => ?_); rw [mul_left_comm P,← p2_g,
   div_eq_mul_inv ((m : ℂ)-_),u1,div_eq_mul_inv (((m : ℂ)-_)^2),mul_inv,u1]
  dsimp only [H,P,O,a,y]; push_cast
  exact congrArg₂ (· * ·) (by ring1) (congrArg p2_e (by ring1))
 have hH : Summable H := .of_norm_bounded ((p2_sp (mul_pos pi_pos t2)
   (half_pos (mul_pos pi_pos hi)) (u.2,-X)).mul_left (Real.sqrt 3 + ‖t‖)) fun ⟨b,m⟩ => by
  set x : ℝ:=b+u.2; set y : ℝ:=m-X
  rw [show H (b,m) = (-(t/2)*y+W*x)*p2_e (t/4*(y^2 : ℝ)+V/2*(x^2 : ℝ) +
   ((u.1*m-O+x*(Y-y/2) : ℝ) : ℂ)) by dsimp [H,x,y]; push_cast; congr 2; ring1,
   norm_mul,p2_x,← mul_assoc]
  simp only [add_im,ofReal_im,add_zero,mul_comm _ ((_^2 : ℝ) : ℂ),im_ofReal_mul,div_ofNat_im]
  refine mul_le_mul ((norm_add_le ..).trans ?_) (congrArg rexp (by dsimp [x,y]; ring1)).le
   (Real.exp_nonneg _) (mul_nonneg (add_nonneg p2_X.le (norm_nonneg t))
    (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  simp only [W,norm_mul,norm_neg,norm_div,norm_I,one_mul,Complex.norm_ofNat,norm_real,
   Real.norm_eq_abs,abs_of_pos p2_X]
  rw [show (m : ℝ) + -X = y from rfl]; have:=p2_X; have:=norm_nonneg t
  linarith [mul_le_mul_of_nonneg_right (by linarith : ‖t‖ / 2 ≤ Real.sqrt 3 + ‖t‖) (abs_nonneg y),
   mul_le_mul_of_nonneg_right (by linarith : Real.sqrt 3/2 ≤ Real.sqrt 3 + ‖t‖) (abs_nonneg x)]
 let K (q : ℤ × ℤ):=((q.1 - X)/2 + I/Real.sqrt 3*(q.2 - (Y - (q.1 - X)/2)))*p2_e (t *
  ((q.1-X)^2/4+(q.2-(Y-(q.1-X)/2))^2/3)+(u.1*q.1+u.2*q.2-O))
 have s2 (m : ℤ) : (∑' b,H (b,m)) = 1/(-I*V)^(1/2 : ℂ)*(-t * ∑' n,K (m,n)):=by
  set D : ℂ:=m-X; set E : ℂ:=Y-D/2; set P:=W*p2_e (t/4*D^2+(u.1*m-O +
   u.2*E)); have wn : W ≠ 0:=div_ne_zero (mul_ne_zero I_ne_zero p2_s) two_ne_zero
  have v1 : V⁻¹ = -(2*t/3):=inv_eq_of_mul_eq_one_right (by
   dsimp [V,Z]; simp only [div_eq_mul_inv]; linear_combination mul_inv_cancel₀ tn)
  rw [tsum_congr fun b : ℤ => show _ = P*((b+(u.2 : ℂ) + -(t/2)*D/W) *
    p2_e (V/2*(b+(u.2 : ℂ))^2+b*E)) by
    dsimp only [H,P,D,E]; rw [mul_assoc W,mul_left_comm (p2_e _),← p2_g,← mul_assoc W]
    exact congrArg₂ (· * ·) (by rw [mul_add W (_+_),mul_div_cancel₀ _ wn]; ring1)
     (congrArg p2_e (by ring1)),tsum_mul_left,p2_js u.2 E _ t2,mul_left_comm P]
  refine congrArg _ (tsum_mul_left.symm.trans ((tsum_congr fun n => ?_).trans tsum_mul_left))
  dsimp only [K,P,D,E]; rw [mul_assoc W,mul_left_comm (p2_e _),← p2_g,← mul_assoc W,
   ← mul_assoc (-t)]; refine congrArg₂ (· * ·) ?_ (congrArg p2_e
    (by rw [div_eq_mul_inv (((n : ℂ)-_)^2),mul_inv,v1]; ring1))
  rw [mul_add,mul_div_cancel₀ _ wn,div_eq_mul_inv ((n : ℂ)-_),v1,is]; dsimp [W]; ring1
 let e : Fin 3 × ℤ × ℤ ≃ ℤ × ℤ:=⟨fun ⟨j,a,b⟩ => (2*a - b,2*b - a + j.1),fun ⟨m,n⟩ =>
  (⟨((2*m+n) % 3).toNat,by omega⟩,(2*m+n)/3,(m+2*n-2*((2*m+n) % 3))/3),
  fun ⟨j,_,_⟩ => by have:=j.2; ext <;> dsimp only <;> omega,
  fun _ => by ext <;> dsimp only <;> omega⟩
 have ke (j p) : K (e (j,p)) =
   p2_e ((p2_B u ((j.1 : ℝ) • p2_d) : ℂ)/2)*p2_i (-v+(j.1 : ℝ) • p2_d) u t p:=by
  dsimp [e,K,O,X,Y,p2_i,p2_z,p2_Q,p2_B,p2_d,p2_w,omegaComplex]
  rw [mul_left_comm,← p2_g,is]; push_cast
  exact congrArg₂ (· * ·) (by ring1) (congrArg p2_e (by ring1))
 have ks : Summable (K ∘ e) := .of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
  ⟨fun j => (((p2_U _ u hi).mul_left _).congr fun p => (ke j p).symm).norm,
   (hasSum_fintype _).summable⟩)
 have sw {f : ℤ × ℤ → ℂ} (h : Summable f) : (∑' p,f p) = ∑' b,∑' a,f (a,b) :=
  ((Equiv.prodComm _ _).tsum_eq f).symm.trans (p2_L ((Equiv.prodComm _ _).summable_iff.mpr h))
 dsimp only [p2_b]; rw [sw (p2_U u v zi),tsum_congr s1,tsum_mul_left,← p2_L hH,sw hH,
  tsum_congr s2,tsum_mul_left,tsum_mul_left,← p2_L (e.summable_iff.mp ks),← e.tsum_eq,
  (p2_L ks : (∑' x,K (e x)) = _),tsum_fintype,
  Finset.sum_congr rfl fun j _ => (tsum_congr (ke j)).trans (tsum_mul_left ..)]
 simp only [← mul_assoc]; refine congrArg (· * _) ?_
 rw [mul_assoc (t^(-2 : ℤ)),p2_9c tn,zpow_neg,zpow_ofNat]; simp only [div_eq_mul_inv]
 linear_combination I*(Real.sqrt 3 : ℂ)⁻¹ * mul_inv_cancel₀ (pow_ne_zero 2 tn)
private theorem p2_I {g} (hg : IsSL2Z g) {t : ℂ} (ht : 0 < t.im) : (g 1 0 : ℂ)*t + g 1 1 ≠ 0 :=
 fun z => by
  have i:=congrArg Complex.im z
  rw [Complex.add_im,Complex.intCast_im,add_zero,← Complex.ofReal_intCast,Complex.im_ofReal_mul,
   Complex.zero_im] at i
  have c : g 1 0 = 0:=Int.cast_eq_zero.mp ((mul_eq_zero.mp i).resolve_right ht.ne')
  rw [c,Int.cast_zero,zero_mul,zero_add,Int.cast_eq_zero] at z
  have h : g 0 0*g 1 1-g 0 1*g 1 0 = 1:=hg; rw [c,z] at h; omega
open Complex in
private theorem p2_n {g} (hg : IsSL2Z g) {t : ℂ} (ht : 0 < t.im) : 0 < (p2_o g t).im:=by
 rw [p2_o,moebiusAct,div_im]; simp only [add_re,add_im,mul_re,mul_im,intCast_re,intCast_im,
  zero_mul,sub_zero,add_zero,← sub_div,show (g 0 0 : ℝ)*t.im*(g 1 0*t.re+g 1 1) -
   (g 0 0*t.re+g 0 1)*(g 1 0*t.im) = t.im by
   linear_combination t.im*(by exact_mod_cast hg : (g 0 0 : ℝ)*g 1 1-g 0 1*g 1 0 = 1)]
 exact div_pos ht (normSq_pos.mpr (p2_I hg ht))
private theorem p2_E {a b g t} (h : a (p2_o g t) = b (p2_o g t)) : p2_S a g t = p2_S b g t :=
 congrArg (_ * ·) h
private theorem p2_ma (A B : Matrix (Fin 2) (Fin 2) ℤ) (i j) :
  (A*B) i j = A i 0*B 0 j+A i 1*B 1 j:=Fin.sum_univ_two fun k => A i k*B k j
private theorem p2_q {f a b} (hb : IsSL2Z b) {t} (ht : 0 < t.im) :
  p2_S (p2_S f a) b t = p2_S f (a*b) t:=by
 have d:=p2_I hb ht; dsimp only [p2_S,slashTwo,moebiusAct]
 simp only [p2_ma,Int.cast_add,Int.cast_mul]
 have e (x y : ℂ) : (x*(((b 0 0 : ℂ)*t + b 0 1)/(b 1 0*t + b 1 1)) + y) *
   (b 1 0*t+b 1 1) = (x*b 0 0+y*b 1 0)*t+(x*b 0 1+y*b 1 1):=by
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ d]; ring1
 rw [← e (a 1 0) (a 1 1),← e (a 0 0) (a 0 1),mul_div_mul_right _ _ d,mul_zpow]; ring1
private theorem p2_7 (f g t) : p2_S f (-g) t = p2_S f g t:=by
 simp only [p2_S,slashTwo,moebiusAct,Matrix.neg_apply,Int.cast_neg,zpow_neg,zpow_ofNat]
 rw [← neg_sq,← neg_div_neg_eq ((g 0 0 : ℂ)*_ + _)]; congr 2 <;> [congr 1; congr 1] <;> ring1
private theorem p2_R (f k t) : p2_S f (mat2 1 k 0 1) t = f (t + k):=by
 dsimp only [p2_S,slashTwo,moebiusAct,mat2,Fin.isValue,↓reduceIte,Fin.reduceEq]; push_cast
 rw [zero_mul,zero_add,one_zpow,one_mul,one_mul,div_one]
private theorem p2_sS (f t) : p2_S f (mat2 0 (-1) 1 0) t = t^(-2 : ℤ)*f (-1/t):=by
 dsimp only [p2_S,slashTwo,moebiusAct,mat2,Fin.isValue,↓reduceIte,Fin.reduceEq]; push_cast
 rw [one_mul,add_zero,zero_mul,zero_add]
private theorem p2_mx {A B : Matrix (Fin 2) (Fin 2) ℤ} (a : A 0 0 = B 0 0) (b : A 0 1 = B 0 1)
  (c : A 1 0 = B 1 0) (d : A 1 1 = B 1 1) : A = B :=
 funext fun i => funext fun j => match i,j with | 0,0 => a | 0,1 => b | 1,0 => c | 1,1 => d
private theorem p2_mm (a b c d e f g h) : mat2 a b c d*mat2 e f g h =
  mat2 (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) :=
 p2_mx (p2_ma _ _ 0 0) (p2_ma _ _ 0 1) (p2_ma _ _ 1 0) (p2_ma _ _ 1 1)
private theorem p2_mn (a b c d) : -mat2 a b c d = mat2 (-a) (-b) (-c) (-d):=p2_mx rfl rfl rfl rfl
private theorem p2_sm {a b} (X : IsSL2Z a) (Y : IsSL2Z b) : IsSL2Z (a*b):=by
 unfold IsSL2Z at *; simp only [p2_ma]; linear_combination (b 0 0*b 1 1 - b 0 1*b 1 0)*X + Y
private theorem p2_sT (k) : IsSL2Z (mat2 1 k 0 1):=by change 1*1 - k*0 = 1; ring1
private theorem p2_sL (c) : IsSL2Z (mat2 1 0 c 1):=by change 1*1 - 0*c = 1; ring1
private theorem p2_c0 {g} (h : IsSL2Z g) (c : g 1 0 = 0) :
  (g 1 1 = 1 ∧ g = mat2 1 (g 0 1) 0 1) ∨ (g 1 1 = -1 ∧ g = -mat2 1 (-g 0 1) 0 1) :=
 (Int.eq_one_or_neg_one_of_mul_eq_one' (by change _ - _ = 1 at h; rwa [c,mul_zero,sub_zero] at h
  )).imp (fun ⟨a,d⟩ => ⟨d,p2_mx a rfl c d⟩) fun ⟨a,d⟩ =>
   ⟨d,p2_mn 1 (-g 0 1) 0 1 ▸ p2_mx a (neg_neg _).symm c d⟩
private noncomputable def p2_v (x : ℤ × ℤ) : ℝ × ℝ:=(x.1/21,x.2/21)
open Finset in
private theorem p2_8 {t : ℂ} (ht : 0 < t.im) : p2_f t = 3*p2_h/7 * ∑ i : Fin 6,
  p2_J (p2_r (i.1+1))*p2_e ((i.1+1 : ℤ)/14) *
   p2_b (p2_v (7,0)) (p2_v (12*(i.1+1),15*(i.1+1))) (9*t):=by
 rw [p2_fl ht]; simp only [p2_b,← tsum_mul_left]
 rw [← Summable.tsum_finsetSum fun _ _ =>
  (p2_U _ _ (p2_mi 9 ht)).mul_left _,← tsum_mul_left]
 refine tsum_congr fun p => ?_; rw [p2_g1,mul_sum,mul_sum,sum_mul,sum_mul]
 refine sum_congr rfl fun i _ => ?_; set r : ℤ:=i.1 + 1
 unfold p2_i p2_v p2_z p2_Q p2_B p2_C eisensteinToComplex p2_N eisensteinNorm p2_w
 set z : ℂ:=(1 + 3*p.1 : ℤ) + (3*p.2 : ℤ)*omegaComplex
 rw [show ((p.1 + (7 : ℤ)/21 : ℝ) : ℂ) + (p.2 + (0 : ℤ)/21 : ℝ)*omegaComplex = z/3 by
  dsimp only [z]; push_cast; ring1]; simp only [← mul_assoc]
 rw [mul_right_comm _ _ z,mul_assoc _ (p2_e _),← p2_g,mul_right_comm _ _ (z/3),
  mul_assoc _ (p2_e _),← p2_g,show 3*p2_h/7*p2_J (p2_r r)*(z/3) =
   p2_h/7*p2_J (p2_r r)*z by ring1]; congr 2; push_cast; ring1
private theorem p2_vz (n p : ℤ × ℤ) : ∃ k : ℤ,p2_B (p.1,p.2) (n.1,n.2) = k :=
 ⟨2*p.1*n.1 - p.1*n.2 - p.2*n.1 + 2*p.2*n.2,by dsimp only [p2_B]; push_cast; ring1⟩
private theorem p2_nd (x y : ℤ) (h : y ≠ 0) : ∃ k,2 * |x + k*y| ≤ |y| := by
 set b := |y|; set k := -((2*x + b)/(2*b)); have:=abs_pos.mpr h
 have q : 2 * |x + k*b| ≤ b:=by
  rw [← abs_of_pos (zero_lt_two' ℤ),← abs_mul,show 2*(x+k*b) = (2*x+b) % (2*b)-b by
   linear_combination -Int.mul_ediv_add_emod (2*x+b) (2*b)]
  have:=Int.emod_nonneg (2*x+b) (by omega : 2*b ≠ 0)
  have:=Int.emod_lt_of_pos (2*x+b) (by omega : 0 < 2*b)
  exact abs_le.mpr ⟨by omega,by omega⟩
 exact if p : 0 ≤ y then ⟨k,abs_of_nonneg p ▸ q⟩ else
  ⟨-k,by simpa only [b,abs_of_neg (not_le.mp p),mul_neg,neg_mul,neg_neg] using q⟩
open Complex Real Finset in
private theorem p2_gK (q : ℤ) (u v) {t} (ht : 0 < t.im) :
  p2_S (p2_b u v) (mat2 1 0 (3*q) 1) t = p2_b (u+(3*(q : ℝ)) • v) v t:=by
 have S : IsSL2Z (mat2 0 (-1) 1 0):=rfl; set u' := u + (3*(q : ℝ)) • v; set C : ℂ:=I/Real.sqrt 3
 have s1 {w} (W : 0 < w.im) : p2_S (p2_b u v) (mat2 0 (-1) 1 0*mat2 1 (-3*q) 0 1) w = C *
   ∑ j : Fin 3,p2_e ((p2_B u' ((j.1 : ℝ) • p2_d) : ℂ)/2) *
    p2_b (-v+(j.1 : ℝ) • p2_d) u' w:=by
  rw [← p2_q (p2_sT _) W,p2_R,p2_sS,p2_9 u v (by rwa [add_im,intCast_im,add_zero])]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [p2_T,show u+((-3*q : ℤ) : ℝ) • (-v+(j.1 : ℝ) • p2_d) =
    u' + (((-q*j.1 : ℤ) : ℝ),((-2*q*j.1 : ℤ) : ℝ)) by
     ext <;> dsimp [u',p2_d] <;> push_cast <;> ring1,
   p2_sv _ u' _ (p2_vz (-q*j.1,-2*q*j.1)),← mul_assoc,← p2_g,← p2_p _ (q*(j.1 : ℤ)^2)]
  congr 2; dsimp [u',p2_B,p2_d]; push_cast; ring1
 have s2 (j : Fin 3) : p2_e ((p2_B u' ((j.1 : ℝ) • p2_d) : ℂ)/2) *
   (t^(-2 : ℤ)*p2_b (-v+(j.1 : ℝ) • p2_d) u' (-1/t)) = C * ∑ k : Fin 3,
    p2_e ((p2_B (-v) ((k.1 : ℝ) • p2_d) : ℂ)/2)*p2_b (-u' + (k.1 : ℝ) • p2_d) (-v) t *
     p2_w^(2*(j.1 : ℤ)*k.1 % 3).toNat:=by
  rw [p2_9 _ _ ht,mul_left_comm,mul_sum]; refine congrArg _ (sum_congr rfl fun k _ => ?_)
  rw [p2_sv _ (-v) _ (fun p => ⟨p.2*j.1,by dsimp [p2_B,p2_d]; push_cast; ring1⟩),← p2_P,
   ← mul_assoc,← mul_assoc,← p2_g,← p2_g,mul_right_comm,← p2_g]
  congr 2; dsimp [u',p2_B,p2_d]; push_cast; ring1
 rw [show mat2 1 0 (3*q) 1 = -(mat2 0 (-1) 1 0*mat2 1 (-3*q) 0 1*mat2 0 (-1) 1 0) by
   rw [p2_mm,p2_mm,p2_mn]; congr 1 <;> ring1,
  p2_7,← p2_q S ht,p2_E (b:=fun w => C * ∑ j : Fin 3,
   p2_e ((p2_B u' ((j.1 : ℝ) • p2_d) : ℂ)/2)*p2_b (-v+(j.1 : ℝ) • p2_d) u' w)
  (s1 (p2_n S ht)),p2_sS,mul_left_comm,mul_sum,
  sum_congr rfl fun j _ => (mul_left_comm (t^(-2 : ℤ)) _ _).trans (s2 j),← mul_sum,← mul_assoc,
  sum_comm,sum_congr rfl fun _ _ => (mul_sum ..).symm,Fin.sum_univ_three]
 simp only [Fin.sum_univ_three,Fin.isValue,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.cast_zero,
  zero_smul,add_zero]
 change C*C*(p2_e ((p2_B (-v) 0 : ℂ)/2)*p2_b (-u') (-v) t*(p2_w^0 + p2_w^0 +
  p2_w^0)+_*(p2_w^0+p2_w^2+p2_w^1)+_*(p2_w^0+p2_w^1+p2_w^2)) = _
 rw [show p2_b (-u') (-v) t = -p2_b u' v t by
   rw [p2_b,p2_b,← tsum_neg,← (Equiv.neg _).tsum_eq]; refine tsum_congr fun p => ?_
   simp only [p2_i,p2_z,p2_Q,p2_B,Equiv.neg_apply,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,
    ← neg_mul]; push_cast; exact congrArg₂ (· * ·) (by ring1) (congrArg p2_e (by ring1)),
  show p2_B (-v) 0 = 0 by dsimp only [p2_B,Prod.fst_zero,Prod.snd_zero]; ring1,pow_zero,pow_one,
  p2_k,ofReal_zero,zero_div,p2_e,
  mul_zero,Complex.exp_zero,show C*C = -1/3 by dsimp [C]; rw [← sq,div_pow,I_sq,p2_5]]
 ring1
private theorem p2_gL (M) : ∀ g,InGamma0 3 g → g 1 1 % 3 = 1 → (g 1 0).natAbs ≤ M →
  ∀ u v {t},0 < t.im → p2_S (p2_b u v) g t =
   p2_b ((g 0 0 : ℝ) • u+(g 1 0 : ℝ) • v) ((g 0 1 : ℝ) • u+(g 1 1 : ℝ) • v) t:=by
 induction M with
 | zero =>
  intro g hg Y _ u v t _; rcases p2_c0 hg.1 (by omega) with ⟨_,e⟩ | ⟨_,_⟩
  · rw [e,p2_R,p2_T]; congr 1 <;> (ext <;> dsimp [mat2] <;> ring1)
  · omega
 | succ M ih =>
  intro g hg Y _ u v t ht; if le : (g 1 0).natAbs ≤ M then exact ih g hg Y le u v ht else
  have Z : g 1 0 ≠ 0:=by omega
  obtain ⟨c,H⟩:=hg.2; rw [Nat.cast_ofNat] at H; obtain ⟨k,hk⟩:=p2_nd (g 1 1) (g 1 0) Z
  set d:=g 1 1+k*g 1 0; set D:=g 0 0*k+g 0 1
  have : 2 * |d| ≤ 3 * |c| := hk.trans_eq (by rw [H,abs_mul]; rfl)
  obtain ⟨q,hq⟩:=p2_nd c d fun z => absurd (⟨-(D*c),by
   have : g 0 0*g 1 1-g 0 1*g 1 0 = 1:=hg.1
   dsimp [d,D] at z ⊢; linear_combination z*g 0 0-H*(g 0 0*k+g 0 1)-this⟩ :
   (3 : ℤ) ∣ 1) (by omega)
  set G:=mat2 (g 0 0+3*q*D) D (3*(c+q*d)) d
  have E : G = g*mat2 1 k 0 1*mat2 1 0 (3*q) 1:=by
   refine p2_mx ?_ ?_ ?_ ?_ <;>
    (simp only [p2_ma]; dsimp [G,D,d,mat2]; first | (rw [H]; ring1) | ring1)
  have lt : (G 1 0).natAbs ≤ M:=by
   have : 0 < |c| := abs_pos.mpr fun z => Z (by rw [H,z,mul_zero])
   have : ((G 1 0).natAbs : ℤ) = 3 * |c+q*d| := by
    rw [← Int.abs_eq_natAbs]; change |3*_| = _; rw [abs_mul]; rfl
   have : ((g 1 0).natAbs : ℤ) = 3 * |c| := by rw [← Int.abs_eq_natAbs,H,abs_mul]; rfl
   have:=Int.ofNat_lt.mp (by omega : ((G 1 0).natAbs : ℤ) < (g 1 0).natAbs); omega
  have U:=p2_sL (3 * -q); have T:=p2_sT (-k); have W:=p2_n T ht
  have eg : g = G*mat2 1 0 (3 * -q) 1*mat2 1 (-k) 0 1:=by
   refine p2_mx ?_ ?_ ?_ ?_ <;>
    (simp only [p2_ma]; dsimp [G,D,d,mat2]; first | (rw [H]; ring1) | ring1)
  nth_rw 1 [eg]; rw [← p2_q T ht,p2_E (b:=p2_b ((g 0 0 : ℝ) • u+(g 1 0 : ℝ) • v)
    ((D : ℝ) • u+(d : ℝ) • v)) (by
   rw [← p2_q U W,p2_E (ih G ⟨E ▸ p2_sm (p2_sm hg.1 (p2_sT k)) (p2_sL _),⟨_,rfl⟩⟩
    (by change d % 3 = 1; dsimp [d]; rwa [H,mul_left_comm,Int.add_mul_emod_self_left]) lt u v
    (p2_n U W)),p2_gK _ _ _ W]; congr 1; ext <;> (dsimp [G,mat2]; rw [H]; push_cast; ring1)),
   p2_R,p2_T]
  congr 1; ext <;> dsimp [D,d,G,mat2] <;> push_cast <;> ring1
open Complex Finset in
private theorem p2_gg {g} (hg : InGamma0 189 g) (Y : g 1 1 % 3 = 1) {t} (ht : 0 < t.im) :
  p2_S p2_f g t = eps7 (g 1 1)*p2_f t:=by
 set a:=g 0 0; set b:=g 0 1; set d:=g 1 1; obtain ⟨c,H⟩:=hg.2; rw [Nat.cast_ofNat] at H
 have Q : a*d - 189*b*c = 1:=by have : a*d - b*g 1 0 = 1:=hg.1; rwa [H,← mul_assoc,
  mul_comm b 189] at this
 have ad : a*d = 1 + 189*(b*c):=by linear_combination Q
 have d7 : d % 7 ≠ 0:=fun h => by have:=congrArg (· % 7) ad; rw [Int.mul_emod,h] at this; omega
 set q:=(a - 1)/3; have X : a = 1 + 3*q:=by
  have:=congrArg (· % 3) ad; rw [Int.mul_emod,Y] at this; omega
 have J : (g 1 0 : ℂ)*t + d = (21*c : ℤ)*(9*t) + d:=by rw [H]; push_cast; ring1
 change ((g 1 0 : ℂ)*t + d)^(-2 : ℤ)*p2_f (p2_o g t) = _
 rw [p2_8 (p2_n hg.1 ht),p2_8 ht,p2_u (by omega),show 9*p2_o g t =
   p2_o (mat2 a (9*b) (21*c) d) (9*t) by
   change 9*(((a : ℂ)*t+b)/(g 1 0*t+d)) = ((a : ℂ)*(9*t)+(9*b : ℤ)) /
    ((21*c : ℤ)*(9*t)+d); rw [← J,← mul_div_assoc]; congr 1; push_cast; ring1,
  J,mul_left_comm,mul_left_comm (p2_r d)]; congr 1; rw [mul_sum]
 conv_rhs => rw [← p2_s7 d7 fun z =>
  p2_J (p2_r z)*p2_e (z/14)*p2_b (p2_v (7,0)) (p2_v (12*z,15*z)) (9*t),mul_sum]
 refine sum_congr rfl fun i _ => ?_; set r : ℤ:=i.1 + 1
 set g' := mat2 a (9*b) (21*c) d
 have es : ((21*c : ℤ)*(9*t) + d)^(-2 : ℤ) *
   p2_b (p2_v (7,0)) (p2_v (12*r,15*r)) (p2_o g' (9*t)) = _ :=
  p2_gL _ g' ⟨by change a*d-9*b*(21*c) = 1; linear_combination Q,
   ⟨7*c,by change 21*c = (3 : ℕ)*(7*c); push_cast; ring1⟩⟩ Y le_rfl _ _
   (p2_mi 9 ht)
 rw [mul_left_comm,es]
 set k:=d*r/7; set r' := d*r % 7; set m:=(q + 12*c*r,15*c*r)
 set n:=(3*b + 4*k,5*k); set v' := p2_v (12*r',15*r') + ((n.1 : ℝ),(n.2 : ℝ))
 have P : (d : ℝ)*r = 7*k + r' := by exact_mod_cast (Int.mul_ediv_add_emod (d*r) 7).symm
 rw [show ((mat2 a (9*b) (21*c) d 0 0 : ℤ) : ℝ) • p2_v (7,0) + _ =
   ((p2_v (7,0)).1+m.1,(p2_v (7,0)).2+m.2) by
   ext <;> (dsimp [g',mat2,p2_v,m]; rw [X]; push_cast; ring1),
  show ((mat2 a (9*b) (21*c) d 0 1 : ℤ) : ℝ) • p2_v (7,0)+_ = v' from Prod.ext
   (by dsimp [g',mat2,v',p2_v,n]; push_cast; linear_combination 4/7*P)
   (by dsimp [g',mat2,v',p2_v,n]; push_cast; linear_combination 5/7*P),
  show p2_b ((p2_v (7,0)).1+m.1,(p2_v (7,0)).2+m.2) v' (9*t) =
   p2_e (-(p2_B (m.1,m.2) v' : ℂ)/2)*p2_b (p2_v (7,0)) v' (9*t) by
   rw [p2_b,p2_b,← (Equiv.addRight (-m)).tsum_eq,← tsum_mul_left]; refine tsum_congr fun p => ?_
   dsimp [p2_i,p2_z,p2_Q,p2_B]; rw [mul_left_comm,← p2_g]; push_cast
   exact congrArg₂ (· * ·) (by ring1) (congrArg p2_e (by ring1)),
  p2_sv _ _ _ (p2_vz n),show p2_J (p2_r r) = p2_r d*p2_J (p2_r r') by
   rw [p2_j,p2_3,map_mul,← mul_assoc,p2_J,mul_conj,normSq_eq_norm_sq,p2_ra d7,one_pow,
    ofReal_one,one_mul]]
 simp only [← mul_assoc]; refine congrArg (· * _) ?_
 rw [mul_assoc (p2_r d*_),mul_assoc (p2_r d*_),← p2_g,← p2_g,← p2_p (r' / 14)
  (-27*b*c*r-3*q*b-9*c*r*r' - 63*c*r*k+b+k)]
 congr 2; dsimp [v',p2_v,p2_B,m,n]; push_cast
 linear_combination -(r : ℂ)/14*(by exact_mod_cast (by rw [X] at Q; linear_combination Q :
   3*q*d = _) : (3 : ℂ)*q*d = 1+189*b*c-d) +
  (3*q+1)/14*(by exact_mod_cast P : (d : ℂ)*r = 7*k+r')
private theorem p2_gm {g} (hg : InGamma0 189 g) {t} (ht : 0 < t.im) :
  p2_S p2_f g t = eps7 (g 1 1)*p2_f t:=by
 have d3 : g 1 1 % 3 ≠ 0:=fun h => by
  obtain ⟨c,H⟩:=hg.2; have u:=congrArg (· % 3) (show g 0 0*g 1 1 = 1+189*(g 0 1*c) by
   have e : g 0 0*g 1 1-g 0 1*g 1 0 = 1:=hg.1; rw [H,Nat.cast_ofNat] at e
   linear_combination e)
  rw [Int.mul_emod,h] at u; omega
 if h : g 1 1 % 3 = 1 then exact p2_gg hg h ht else
 rw [← p2_7,p2_gg ⟨by unfold IsSL2Z at *; simp only [Matrix.neg_apply,neg_mul_neg]; exact hg.1,
  let ⟨c,e⟩:=hg.2; ⟨-c,by change -g 1 0 = _; rw [e,mul_neg]⟩⟩ (by change -g 1 1 % 3 = 1; omega) ht]
 change eps7 (-g 1 1)*_ = _; rw [p2_u (by omega),p2_rn,← p2_u d3]
private def p2_cD (f : ℂ → ℂ) :=
 ∃ C ≥ 0, ∀ t : ℂ, 1 ≤ t.im → ‖f t‖ ≤ C*Real.exp (-(Real.pi/441)*t.im)
open Complex Real in
private theorem p2_cE (a b) : p2_cD (p2_b (p2_v a) (p2_v b)) :=
 ⟨_,tsum_nonneg fun _ => mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (exp_nonneg _),
  fun t W => by
   have hi:=zero_lt_one.trans_le W
   refine ((norm_tsum_le_tsum_norm (p2_U _ _ hi).norm).trans ((p2_U _ _ hi).norm.tsum_le_tsum
    (fun p => ?_) ((p2_4 pi_pos (p2_v a)).mul_right _))).trans_eq tsum_mul_right
   rw [p2_i,norm_mul,p2_x,add_im,ofReal_im,add_zero,mul_comm t,im_ofReal_mul]; dsimp [p2_v]
   set A:=21*p.1+a.1; set B:=21*p.2+a.2
   have ex : (p.1 : ℝ)+a.1/21 = A/21:=by dsimp [A]; push_cast; ring1
   have ey : (p.2 : ℝ)+a.2/21 = B/21:=by dsimp [B]; push_cast; ring1
   if z : A = 0 ∧ B = 0 then simp only [ex,ey,z.1,z.2,Int.cast_zero,zero_div,p2_z,ofReal_zero,
    zero_mul,add_zero,norm_zero,abs_zero,le_refl] else
   have h1 : 1 ≤ A^2-A*B+B^2:=by
    by_contra h; have:=sq_nonneg (2*A-B); have:=sq_nonneg B
    have q:=sq_eq_zero_iff.mp (by linarith : B^2 = 0)
    exact z ⟨sq_eq_zero_iff.mp (by have:=sq_nonneg A; rw [q] at h; omega),q⟩
   set Q:=p2_Q (p.1+a.1/21,p.2+a.2/21); have q1 : 1/441 ≤ Q:=by
    rw [show Q = (A^2-A*B+B^2 : ℤ)/441 by
     dsimp [Q,p2_Q]; rw [ex,ey]; push_cast; ring1]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (p2_rp 441).le
   have u:=le_mul_of_one_le_right ((div_nonneg zero_le_one (p2_rp 441).le).trans q1) W
   rw [mul_assoc (_+_),← Real.exp_add]; refine mul_le_mul (p2_zl ..) (Real.exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left u pi_pos.le,
     mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q1 hi.le) pi_pos.le]))
    (Real.exp_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))⟩
private theorem p2_cG {n} : ∀ (z : Fin n → ℂ) (F : Fin n → ℂ → ℂ) g,
  (∀ i,p2_cD (F i)) → (∀ t : ℂ,1 ≤ t.im → g t = ∑ i,z i*F i t) → p2_cD g:=by
 induction n with
 | zero => exact fun _ _ _ _ e => ⟨0,le_rfl,fun t h => by
  rw [e t h,Finset.univ_eq_empty,Finset.sum_empty,norm_zero,zero_mul]⟩
 | succ _ ih =>
  intro z F _ hf e
  obtain ⟨A,hA,p⟩:=ih (z ∘ Fin.castSucc) (F ∘ Fin.castSucc) _ (fun _ => hf _) fun _ _ => rfl
  obtain ⟨B,hB,q⟩:=hf (Fin.last _)
  exact ⟨A + ‖z _‖ * B,add_nonneg hA (mul_nonneg (norm_nonneg _) hB),fun t h => by
   rw [e t h,Fin.sum_univ_castSucc,add_mul]; exact (norm_add_le _ _).trans (add_le_add (p t h)
    (by rw [norm_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left (q t h) (norm_nonneg _)))⟩
open Complex Real in
private theorem p2_cJ (M) : ∀ g,IsSL2Z g → (g 1 0).natAbs ≤ M → ∀ a b,
  p2_cD (p2_S (p2_b (p2_v a) (p2_v b)) g):=by
 have H (a b : ℤ × ℤ) (k : ℤ) : p2_cD (p2_S (p2_b (p2_v a) (p2_v b)) (mat2 1 k 0 1)) :=
  let ⟨C,p,h⟩:=p2_cE a (b.1+k*a.1,b.2+k*a.2); ⟨C,p,fun t y => (congrArg norm (by
   rw [p2_R,p2_T]; congr 1; ext <;> dsimp [p2_v] <;> push_cast <;> ring1)).trans_le (h t y)⟩
 induction M with
 | zero =>
  intro g hg _ a b; rcases p2_c0 hg (by omega) with ⟨_,e⟩ | ⟨_,e⟩
  · exact e ▸ H a b _
  · exact let ⟨C,p,h⟩:=H a b (-g 0 1); ⟨C,p,fun t y => by rw [e,p2_7]; exact h t y⟩
 | succ M ih => intro g hg _ a b; if le : (g 1 0).natAbs ≤ M then exact ih g hg le a b else
  have cn : g 1 0 ≠ 0:=by omega
  set q:=g 0 0/g 1 0; set K:=mat2 (-g 1 0) (-g 1 1) (g 0 0 % g 1 0) (g 0 1-q*g 1 1)
  have dv:=Int.mul_ediv_add_emod (g 0 0) (g 1 0); have L : IsSL2Z K:=by
   have h : g 0 0*g 1 1-g 0 1*g 1 0 = 1:=hg
   change -g 1 0*(g 0 1-q*g 1 1) - -g 1 1*(g 0 0 % g 1 0) = 1
   linear_combination h+g 1 1*dv
  have hr : (K 1 0).natAbs ≤ M:=by
   have:=Int.emod_nonneg (g 0 0) cn; have:=Int.emod_lt (g 0 0) cn
   change (g 0 0 % g 1 0).natAbs ≤ M; omega
  let w (j : Fin 3):=(-(b.1+q*a.1)+7*(j.1 : ℤ),-(b.2+q*a.2)+14*(j.1 : ℤ))
  refine p2_cG (fun j => I/Real.sqrt 3*p2_e ((p2_B (p2_v a) ((j.1 : ℝ) • p2_d) : ℂ)/2)) _ _
   (fun j => ih K L hr (w j) a) fun t y => ?_
  have V:=zero_lt_one.trans_le y; have hw:=p2_n L V
  rw [show g = -(mat2 1 q 0 1*mat2 0 (-1) 1 0*K) by
    rw [p2_mm,p2_mm,p2_mn]; exact p2_mx (show g 0 0 = -_ by linear_combination -dv)
     (show g 0 1 = -_ by ring1) (show g 1 0 = -_ by ring1) (show g 1 1 = -_ by ring1),
   p2_7,← p2_q L V,p2_E (p2_q (rfl : IsSL2Z (mat2 0 (-1) 1 0)) hw).symm,
   show p2_S _ K t = ((K 1 0 : ℂ)*t+K 1 1)^(-2 : ℤ)*p2_S (p2_S _ _) _ (p2_o K t) from rfl,
   p2_sS,p2_R,p2_T,p2_9 _ _ hw,
   Finset.mul_sum,Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
    rw [show -(p2_v b+(q : ℝ) • p2_v a)+(j.1 : ℝ) • p2_d = p2_v (w j) by
     ext <;> dsimp [p2_v,p2_d,w] <;> push_cast <;> ring1]; dsimp [p2_S,slashTwo,p2_o]; ring1
open Complex Real Finset in
private theorem p2_fe : IsNormalizedHeckeEigenform 189 eps7 p2_f p2_a:=by
 have m:=heckeCoeff7_multiplicative.2.2.2.2.2.2.2
 refine ⟨⟨eps7_cubic_dirichlet_char.1.1,fun t (V : 0 < t.im) =>
  (hasDerivAt_tsum_of_isPreconnected ((p2_6 (mul_pos pi_pos V) 2).mul_left (4 * π))
   (isOpen_lt continuous_const continuous_im) (convex_halfSpace_im_gt _).isPreconnected
   (fun n z _ => (((hasDerivAt_id z).const_mul _).cexp.const_mul _).congr_deriv
    (by dsimp only [id]; ring1 : _ = p2_a n*(2 * π * I*n*cexp (2 * π * I*n*z))))
   (fun n z (hz : t.im/2 < z.im) => by
    have pn:=mul_nonneg two_pi_pos.le n.cast_nonneg
    rw [norm_mul,norm_mul,p2_1,show ‖2*(π : ℂ)*I*n‖ = 2 * π * n by
     simp only [norm_mul,Complex.norm_ofNat,norm_real,norm_I,Complex.norm_natCast,
      Real.norm_eq_abs,abs_of_pos pi_pos,mul_one],← mul_assoc,← mul_assoc (4 * π)]
    exact mul_le_mul (by linarith [mul_le_mul_of_nonneg_right (p2_t n) pn])
     (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hz.le pn])) (Real.exp_nonneg _)
     (mul_nonneg (mul_nonneg (p2_rp 4).le pi_pos.le) (sq_nonneg _)))
   (half_lt_self V) (p2_K t V).summable (half_lt_self V)).differentiableAt.differentiableWithinAt,
  fun _ h _ => p2_gm h,fun g hg => ?_⟩,p2_K,p2_G,p2_Y,m.1,m.2⟩
 let z (i : Fin 6):=3*p2_h/7*(p2_J (p2_r (i.1 + 1))*p2_e ((i.1 + 1 : ℤ)/14))
 let F (t) := ∑ i,z i*p2_b (p2_v (7,0)) (p2_v (12*(i.1 + 1),15*(i.1 + 1))) t
 have Y : g 0 0*g 1 1 - g 0 1*g 1 0 = 1:=hg
 set u : ℤ := ↑((9*g 0 0).gcd (g 1 0)); set x:=(9*g 0 0).gcdA (g 1 0)
 set y:=(9*g 0 0).gcdB (g 1 0); have X : u = _:=Int.gcd_eq_gcd_ab (9*g 0 0) (g 1 0)
 obtain ⟨A,hA⟩ : u ∣ 9*g 0 0:=Int.gcd_dvd_left ..
 obtain ⟨C,hC⟩ : u ∣ g 1 0:=Int.gcd_dvd_right ..
 obtain ⟨v,Z⟩ : u ∣ 9:=⟨A*g 1 1 - 9*g 0 1*C,by
  linear_combination -9*Y+g 1 1*hA-9*g 0 1*hC⟩
 have P : 0 < u:=(Int.natCast_nonneg _).lt_of_ne' fun h => by dsimp [u] at Z; rw [h] at Z; omega
 have Q : IsSL2Z (mat2 A (-y) C x):=mul_left_cancel₀ P.ne'
  (by change u*(A*x - -y*C) = u*1; linear_combination -X-x*hA-y*hC)
 set k:=9*g 0 1*x + g 1 1*y
 have R : A*k - y*v = 9*g 0 1:=mul_left_cancel₀ P.ne'
  (by linear_combination -k*hA+y*Z-9*g 0 1*X+9*y*Y)
 have S : C*k + x*v = g 1 1:=mul_left_cancel₀ P.ne'
  (by linear_combination -k*hC-x*Z-g 1 1*X-9*x*Y)
 obtain ⟨B,hB,bd⟩:=p2_cG z _ (p2_S F (mat2 A (-y) C x)) (fun _ => p2_cJ _ _ Q le_rfl _ _)
  fun _ _ => by simp only [p2_S,slashTwo,F,mul_sum]; exact sum_congr rfl fun _ _ => by ring1
 have p9:=p2_rp 9
 refine ⟨B + 1,π / 3969,9,add_pos_of_nonneg_of_pos hB zero_lt_one,div_pos pi_pos (p2_rp 3969),
  p9,fun t (V : 0 < t.im) W => ?_⟩
 have vp : 1 ≤ v ∧ v ≤ 9:=⟨pos_of_mul_pos_right (by omega : 0 < u*v) P.le,
  Int.le_of_dvd (by omega) ⟨u,mul_comm u v ▸ Z⟩⟩
 have v1 : (1 : ℝ) ≤ v:=by exact_mod_cast vp.1
 have vr:=zero_lt_one.trans_le v1; have T : (v : ℂ) ≠ 0:=Int.cast_ne_zero.mpr (by omega)
 set w:=((u : ℂ)*t + k)/v; have w9 : t.im/9 ≤ w.im:=by
  rw [show w.im = u*t.im/v by
   dsimp [w]; rw [div_eq_mul_inv,← ofReal_intCast v,← ofReal_inv,mul_comm,im_ofReal_mul]
   rw [add_im,intCast_im,add_zero,← ofReal_intCast u,im_ofReal_mul,div_eq_mul_inv,mul_comm],
  div_le_div_iff₀ p9 vr]
  linarith [mul_le_mul_of_nonneg_left (show (v : ℝ) ≤ 9 by exact_mod_cast vp.2) V.le,
   mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ u by exact_mod_cast P) V.le]
 have U : (g 1 0 : ℂ)*t + g 1 1 = v*(C*w + x):=by
  dsimp only [w]; rw [hC,← S]; push_cast
  rw [mul_add,mul_left_comm (v : ℂ),mul_div_cancel₀ _ T]; ring1
 have cw : (C : ℂ)*w + x ≠ 0:=fun h => p2_I hg V (by rw [U,h,mul_zero])
 rw [show slashTwo = p2_S from rfl,p2_E (b:=fun s => F (9*s)) (by
   rw [p2_8 (p2_n hg V),mul_sum]; exact sum_congr rfl fun _ _ => by ring1),
  show p2_S (fun s => F (9*s)) g t = (v : ℂ)^(-2 : ℤ)*p2_S F (mat2 A (-y) C x) w by
   dsimp only [p2_S,slashTwo,moebiusAct]; rw [U,mul_zpow,mul_assoc]
   change _ = _*(_*F (((A : ℂ)*w+(-y : ℤ))/(C*w+x))); congr 2; congr 1
   rw [← mul_div_assoc,div_eq_div_iff (mul_ne_zero T cw) cw,← mul_assoc _ (v : ℂ)]; congr 1
   dsimp [w]; rw [Int.cast_neg,add_mul,mul_assoc (A : ℂ),div_mul_cancel₀ _ T]
   linear_combination t*(by exact_mod_cast hA : (9 : ℂ)*g 0 0 = u*A) +
    (by exact_mod_cast R.symm : (9 : ℂ)*g 0 1 = A*k-y*v),norm_mul]
 refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
  ((bd w (((one_le_div p9).mpr W).trans w9)).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
   (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left w9 pi_pos.le]))
   (Real.exp_nonneg _) (add_nonneg hB zero_le_one)))
 rw [zpow_neg,zpow_ofNat,norm_inv,norm_pow,Complex.norm_intCast,← Int.cast_abs,
  abs_of_pos (by omega : 0 < v)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ v1)
private noncomputable def p2_A (t : ℂ) (z : ℤ × ℤ) :=
 p2_J (p2_r (z.1 + 4*z.2))*p2_e (-(z.2 : ℂ)/3)*p2_C z*p2_e (p2_N z*t)
open Complex Real in
private theorem p2_aS {t} (h : 0 < t.im) : Summable (p2_A t) :=
 .of_norm_bounded (p2_4 (mul_pos two_pi_pos h) (0,0)) fun z => by
  rw [p2_A,norm_mul,norm_mul,norm_mul,p2_J,RingHomIsometric.norm_map,p2_x,p2_x,
   show (-(z.2 : ℂ)/3).im = 0 by rw [div_ofNat_im,neg_im,intCast_im,neg_zero,zero_div],
   show -2 * π * (p2_N z*t).im =
    -(2 * π * t.im)*p2_Q (z.1,z.2) by
    simp only [p2_N,eisensteinNorm,p2_Q,← ofReal_intCast,im_ofReal_mul]; push_cast; ring1,
   mul_zero,Real.exp_zero,mul_one]; simp only [add_zero]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) (p2_rl _)).trans
   (p2_zl z.1 z.2)) (Real.exp_nonneg _)
open Complex in
private theorem p2_ao {t} (ht : 0 < t.im) : (∑' z,p2_A t z) = -3*p2_F t:=by
 have S:=p2_aS ht
 let D : ℤ × ℤ ≃ ℤ × ℤ:=⟨p2_M (0,1),p2_M (-1,-1),
  fun _ => by ext <;> dsimp [p2_M,eisensteinMul] <;> ring1,
  fun _ => by ext <;> dsimp [p2_M,eisensteinMul] <;> ring1⟩
 have T (z) : p2_A t (D z) = p2_w^((2 - z.1 - z.2) % 3).toNat*p2_A t z:=by
  have h : p2_w*p2_e ((z.2-z.1 : ℤ)/3)*p2_w =
    p2_w^((2-z.1-z.2) % 3).toNat*p2_e (-(z.2 : ℂ)/3):=by
   rw [← p2_P,← (p2_P 1).trans (pow_one _),← p2_g,← p2_g,← p2_g,← p2_p _ (-z.2)]
   congr 1; push_cast; ring1
  dsimp [D,p2_A]; rw [p2_0,p2_nm,p2_c01,show p2_N (0,1) = 1 from rfl,one_mul,
   show (p2_M (0,1) z).1+4*(p2_M (0,1) z).2 = 4*(z.1+4*z.2)+7*(-3*z.2) by
    dsimp [p2_M,eisensteinMul]; ring1,p2_2,p2_3,map_mul,show p2_J (p2_r 4) = p2_w by
    rw [p2_l.2.2.2.2.1,map_pow,p2_cw]; linear_combination p2_w*p2_W,
   show -((p2_M (0,1) z).2 : ℂ) = (z.2-z.1 : ℤ) by dsimp [p2_M,eisensteinMul]; push_cast; ring1]
  linear_combination p2_J (p2_r (z.1+4*z.2))*p2_C z*p2_e (p2_N z*t)*h
 let G (z : ℤ × ℤ):=if (z.1 + z.2) % 3 = 2 ∧ z.2 % 3 = 0 then p2_A t z else 0
 have av {f : ℤ × ℤ → ℂ} (hf : Summable f) :
   3 * ∑' z,f z = ∑' z,(f z+(f ∘ D) z+((f ∘ D) ∘ D) z):=by
  have s1:=D.summable_iff.mpr hf
  rw [Summable.tsum_add (hf.add s1) (D.summable_iff.mpr s1),Summable.tsum_add hf s1]
  simp only [Function.comp_apply]; rw [D.tsum_eq fun z => f (D z),D.tsum_eq]; ring1
 have sG : Summable G := .of_norm_bounded S.norm fun z => by
  dsimp only [G]; split_ifs <;> [exact le_rfl; simp only [norm_zero,norm_nonneg]]
 rw [show (∑' z,p2_A t z) = 3 * ∑' z,G z from mul_left_cancel₀ (OfNat.ofNat_ne_zero (R:=ℂ) 3)
  ((av S).trans (by
   rw [← mul_assoc,mul_comm 3,mul_assoc,av sG,← tsum_mul_left]; refine tsum_congr fun z => ?_
   have e (w : ℤ × ℤ) : ((D w).1+(D w).2) % 3 = (w.1+w.2) % 3:=by
    simp only [D,Equiv.coe_fn_mk,p2_M,eisensteinMul]; omega
   simp only [Function.comp_apply,G,e,T (D z),T z,
    show (2-(D z).1-(D z).2) % 3 = (2-z.1-z.2) % 3 by have:=e z; omega]
   rcases (by omega : (z.1+z.2) % 3 = 0 ∨ (z.1+z.2) % 3 = 1 ∨ (z.1+z.2) % 3 = 2) with
    a | a | a
   · simp only [a,show (0 : ℤ) ≠ 2 by omega,false_and,↓reduceIte,
      show ((2-z.1-z.2) % 3).toNat = 2 by omega]
     linear_combination p2_A t z*(p2_w*p2_W+p2_k)
   · simp only [a,OfNat.one_ne_ofNat,false_and,↓reduceIte,
      show ((2-z.1-z.2) % 3).toNat = 1 by omega]; linear_combination p2_A t z*p2_k
   · simp only [a,true_and,show ((2-z.1-z.2) % 3).toNat = 0 by omega,pow_zero,one_mul,
      show (D z).2 = z.1-z.2 by change (eisensteinMul _ z).2 = _; dsimp [eisensteinMul]; ring1,
      show (D (D z)).2 = -z.1 by
       change (eisensteinMul _ (eisensteinMul _ z)).2 = _; dsimp [eisensteinMul]; ring1]
     rcases (by omega : z.2 % 3 = 0 ∨ z.2 % 3 = 1 ∨ z.2 % 3 = 2) with b | b | b
     · rw [if_pos b,if_neg (by omega),if_neg (by omega)]; ring1
     · rw [if_neg (by omega),if_pos (by omega),if_neg (by omega)]; ring1
     · rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]; ring1)),
  show (∑' z,G z) = -p2_F t by
   rw [← (show Function.Injective fun p : ℤ × ℤ => (3*p.2-3*p.1-1,3*p.2) from
    fun _ _ e => by simp only [Prod.mk.injEq] at e; ext <;> omega).tsum_eq fun z h => by
    simp only [Function.mem_support,G,ne_eq,ite_eq_right_iff,Classical.not_imp] at h
    exact ⟨((z.2-z.1-1)/3,z.2/3),by ext <;> dsimp <;> omega⟩,
    p2_fc t,p2_fl (by rwa [neg_im,p2_J,conj_im,neg_neg]),p2_J,conj_tsum,← tsum_neg]
   refine tsum_congr fun p => ?_; dsimp only [G,p2_A]; rw [if_pos (by omega),
    show -((3*p.2 : ℤ) : ℂ)/3 = (-p.2 : ℤ) by push_cast; ring1,p2_Z,mul_one,
    show _+4*(3*p.2) = -(1+3*p.1+6*p.2)+7*(3*p.2) by ring1,p2_2,p2_rn,
    show p2_N (_,3*p.2) = p2_N (1+3*p.1,3*p.2) by dsimp [p2_N,eisensteinNorm]; ring1,
    map_mul,map_mul,← p2_J,p2_ec,show p2_J (p2_C _) = -p2_C (3*p.2-3*p.1-1,3*p.2) by
     simp only [p2_C,eisensteinToComplex,show omegaComplex = p2_w from rfl,map_add,map_mul,
      map_intCast,p2_cw,p2_k]; push_cast; ring1]
   simp only [p2_J,map_neg,map_mul,map_intCast,conj_conj,mul_neg,neg_neg]; ring1]; ring1
private def p2_aB : Fin 6 × Fin 3 × ℤ × ℤ → ℤ × ℤ:=fun ⟨r,j,a,b⟩ =>
 (-4*a - b + 3*(r.1 + 1) - 2*j.1,a - 5*b + 3*(r.1 + 1) - 3*j.1)
open Complex Real Finset in
private theorem p2_ar {t} (ht : 0 < t.im) (r : Fin 6) : p2_J (p2_r (r.1 + 1)) *
  p2_e ((r.1+1 : ℤ)/14)*p2_b (p2_v (7,0)) (p2_v (12*(r.1+1),15*(r.1+1)))
   (-1/(21*t)) = (21*t)^2*(I/Real.sqrt 3) * ∑ j : Fin 3,
    ∑' p,p2_C (-5,-1)/21*p2_A t (p2_aB (r,j,p)):=by
 set R : ℤ:=r.1 + 1; set C:=p2_C (-5,-1)/21
 have h0:=p2_9 (p2_v (7,0)) (p2_v (12*R,15*R)) (t:=21*t) (p2_mi 21 ht)
 rw [zpow_neg,zpow_ofNat] at h0; have nC : ‖C‖ ^ 2 = 1/21:=by
  rw [norm_div,div_pow,p2_y (-5,-1),Complex.norm_ofNat]; norm_num [p2_N,eisensteinNorm]
 rw [show p2_b _ _ _ = (21*t)^2*(((21*t)^2)⁻¹ * p2_b _ _ _) by
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 (mul_ne_zero (OfNat.ofNat_ne_zero 21)
   (p2_V ht))),one_mul],
  h0,← mul_assoc ((21*t)^2),mul_left_comm _ (_*(I/_)),mul_sum]
 refine congrArg _ (sum_congr rfl fun j _ => ?_)
 rw [show p2_e ((p2_B (p2_v (7,0)) ((j.1 : ℝ) • p2_d) : ℂ)/2) = 1 by
   rw [show p2_B (p2_v (7,0)) ((j.1 : ℝ) • p2_d) = 0 by dsimp [p2_v,p2_B,p2_d]; ring1,ofReal_zero,
    zero_div,p2_e,mul_zero,Complex.exp_zero],
   one_mul,p2_b,
  ← tsum_mul_left]
 refine tsum_congr fun p => ?_
 set z:=p2_aB (r,j,p); set u := -p2_v (12*R,15*R) + (j.1 : ℝ) • p2_d
 have hz : p2_z (p.1 + u.1,p.2 + u.2) = C*p2_C z:=by
  rw [div_mul_eq_mul_div,← p2_0]; unfold p2_z p2_C eisensteinToComplex p2_M eisensteinMul p2_w
  dsimp [u,p2_v,p2_d,z,p2_aB,R]; push_cast; ring1
 have hq : (21 : ℂ)*p2_Q (p.1 + u.1,p.2 + u.2) = p2_N z:=by
  have q:=congrArg (‖·‖ ^ 2) hz; rw [p2_qs,norm_mul,mul_pow,nC,p2_y] at q
  exact_mod_cast (by linear_combination 21*q : 21*p2_Q _ = p2_N z)
 have ph : p2_e (R/14)*p2_e (p2_B (p.1 + u.1/2,p.2 + u.2/2) (p2_v (7,0))) =
   p2_e (-(z.2 : ℂ)/3):=by
  rw [← p2_g,← p2_p _ (-p.1+2*p.2-R+j.1)]; congr 1
  dsimp [p2_v,p2_B,u,p2_d,z,p2_aB,R]; push_cast; ring1
 dsimp only [p2_A,p2_i]; rw [hz,p2_g,show 21*t*_ = (p2_N z : ℂ)*t by
   linear_combination t*hq,
  show z.1+4*z.2 = R+7*(-3*p.2+2*R-2*j.1) by dsimp [z,p2_aB,R]; ring1,p2_2]
 linear_combination C*p2_J (p2_r R)*p2_C z*p2_e (p2_N z*t)*ph
open Complex Real Finset in
private theorem p2_al {t} (h : 0 < t.im) : p2_f (-1/(189*t)) = p2_c*189*t^2*p2_F t:=by
 have J : Function.Injective p2_aB:=fun ⟨r,j,a,b⟩ ⟨r',j',a',b'⟩ e => by
  have d (q : Fin 6) (k : Fin 3) (p) : ((p2_aB (q,k,p)).1+4*(p2_aB (q,k,p)).2) % 7 =
    q.1+1 ∧ ((p2_aB (q,k,p)).1+(p2_aB (q,k,p)).2) % 3 = k.1:=by
   have:=q.2; have:=k.2; dsimp only [p2_aB]; omega
  have:=e ▸ d r j (a,b); have:=d r' j' (a',b')
  obtain rfl : r = r' := Fin.ext (by omega); obtain rfl : j = j' := Fin.ext (by omega)
  simp only [p2_aB,Prod.mk.injEq] at e; congr 2; ext <;> omega
 set C:=p2_C (-5,-1)/21; have K:=((p2_aS h).mul_left C).comp_injective J
 rw [p2_8 (p2_ui (p2_mi 189 h)),show 9*(-1/(189*t)) = -1/(21*t)
   by simp only [div_eq_mul_inv,show (189 : ℂ)*t = 9*(21*t) by ring1,mul_inv]; ring1,
  sum_congr rfl fun r _ => p2_ar h r,← mul_sum,
  show (∑ r,∑ j,∑' p,C*p2_A t (p2_aB (r,j,p))) = ∑' x,C*p2_A t (p2_aB x) from
   ((p2_L K).trans ((tsum_fintype _).trans (sum_congr rfl fun r _ =>
    (p2_L (K.comp_injective fun _ _ h => (Prod.mk.inj h).2)).trans (tsum_fintype _)))).symm,
  J.tsum_eq (f:=fun z => C*p2_A t z) fun z h => by
   rw [Function.mem_support] at h; if q : (z.1+4*z.2) % 7 = 0 then
    exact (h (by simp only [p2_A,← p2_j (z.1+_),q,p2_l.1,map_zero,zero_mul,mul_zero])).elim
   else
    set r:=(z.1+4*z.2) % 7; set j:=(z.1+z.2) % 3
    exact ⟨(⟨(r-1).toNat,by omega⟩,⟨j.toNat,by omega⟩,(-5*z.1+z.2+12*r-7*j)/21,
     (-z.1-4*z.2+15*r-14*j)/21),by
     ext <;> (dsimp only [p2_aB]
              rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]; omega)⟩,
  tsum_mul_left,p2_ao h,p2_c]; dsimp only [C]
 rw [show p2_C (-5,-1) = 7*I*Real.sqrt 3/p2_C (-2,-3) from eq_div_of_mul_eq p2_vn (by
  rw [← p2_0]; unfold p2_C eisensteinToComplex omegaComplex p2_M eisensteinMul; push_cast; ring1)]
 simp only [div_eq_mul_inv]
 linear_combination 189*p2_h*(p2_C (-2,-3))⁻¹ * t^2*p2_F t *
  (mul_inv_cancel₀ p2_s-I_sq*(Real.sqrt 3 : ℂ)*(Real.sqrt 3 : ℂ)⁻¹)
open Complex in
private theorem p2_sf {f a} (hf : HasFourierExpansion f a) (ha : ∀ n, n % 3 ≠ 1 → a n = 0) {t}
  (ht : 0 < t.im) : f (t+1/3) = p2_w*f t:=by
 rw [← (hf _ (by rwa [add_im,div_ofNat_im,one_im,zero_div,add_zero] : 0 < (t + 1/3).im)).tsum_eq,
  ← (hf _ ht).tsum_eq,← tsum_mul_left]
 exact tsum_congr fun n => if h : n % 3 = 1 then by
  have q:=p2_P n; rw [show ((n : ℤ) % 3).toNat = 1 by omega,pow_one,Int.cast_natCast,p2_e,
   ← mul_div_assoc,← mul_one_div] at q; rw [mul_add,exp_add,q]; ring1
 else by rw [ha n h,zero_mul,zero_mul,mul_zero]
private theorem p2_63 {t} (ht : 0 < t.im) : p2_S p2_f (mat2 1 0 63 1) t = p2_w^2*p2_f t:=by
 have hn {z} (hz : 0 < z.im) : p2_S p2_f (mat2 1 0 (-63) 1) z = p2_w*p2_f z:=by
  have zi:=mul_inv_cancel₀ (p2_V hz); set w := -1/(189*z)
  have hw : 0 < w.im:=p2_ui (p2_mi 189 hz); have dn : -(63 : ℂ)*z+1 ≠ 0:=by
   simpa only [mat2,Fin.isValue,one_ne_zero,↓reduceIte,Int.cast_neg,Int.cast_ofNat,Int.cast_one]
    using p2_I (p2_sL (-63)) hz
  have ew : w+1/3 = (63*z - 1) * -w:=by
   simp only [w,div_eq_mul_inv,mul_inv]; linear_combination -(3 : ℂ)⁻¹ * zi
  have v:=p2_al (t:=w+1/3)
   (by rwa [Complex.add_im,Complex.div_ofNat_im,Complex.one_im,zero_div,add_zero])
  rw [show -1/(189*(w+1/3)) = p2_o (mat2 1 0 (-63) 1) z by
    simp only [p2_o,moebiusAct,mat2,Fin.isValue,↓reduceIte,Fin.reduceEq,Int.cast_one,
     Int.cast_zero,Int.cast_neg,Int.cast_ofNat,one_mul,add_zero]
    rw [div_eq_div_iff (mul_ne_zero (OfNat.ofNat_ne_zero 189) (ew ▸ mul_ne_zero (fun h => dn
     (by linear_combination -h)) (neg_ne_zero.mpr (p2_V hw)))) dn]
    simp only [w,div_eq_mul_inv,mul_inv]; linear_combination zi,
   p2_sf p2_cf (fun n h => by rw [heckeCoeff7Conj,← p2_a,p2_H h,map_zero]) hw,
   show p2_c*189*(w+1/3)^2*(p2_w*p2_F w) = (-63*z+1)^2*p2_w *
    (p2_c*189*w^2*p2_F w) by rw [ew]; ring1,← p2_al hw,
   show -1/(189*w) = z by
    simp only [w,div_eq_mul_inv,mul_inv,inv_neg,inv_inv,mul_neg,neg_mul,neg_neg,one_mul]
    rw [← mul_assoc,inv_mul_cancel₀ (OfNat.ofNat_ne_zero (R:=ℂ) 189),one_mul]] at v
  change (((-63 : ℤ) : ℂ)*z+(1 : ℤ))^(-2 : ℤ)*p2_f (p2_o _ z) = _; push_cast
  rw [v,zpow_neg,zpow_ofNat,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 dn),
   one_mul]
 have u:=p2_q (f:=p2_f) (a:=mat2 1 0 (-63) 1) (p2_sL 63) ht
 rw [p2_E (b:=fun z => p2_w*p2_f z) (hn (p2_n (p2_sL 63) ht)),p2_mm,
  (p2_mx rfl rfl rfl rfl : mat2 (1*1+_) (1*0+_) (-63*1+_) (-63*0+_) = mat2 1 0 0 1),
  p2_R,Int.cast_zero,add_zero] at u
 have e : p2_w*p2_S p2_f (mat2 1 0 63 1) t = p2_f t:=by
  dsimp [p2_S,slashTwo] at u ⊢; rw [← u]; ring1
 linear_combination p2_w^2*e - p2_S p2_f (mat2 1 0 63 1) t*p2_W
private theorem p2_hp {M K : ℕ} {c : ℤ → ℂ} (h : ∀ a, c (a + M) = c a) (d : M ∣ K) (a m : ℤ) :
  c (a+m*K) = c a:=by
 obtain ⟨r,rfl⟩:=d; rw [Nat.cast_mul,← mul_assoc,mul_right_comm m]
 induction m*r using Int.induction_on with
 | zero => rw [zero_mul,add_zero]
 | succ _ i => rwa [add_one_mul,← add_assoc,h]
 | pred _ i => rwa [← h (a + _),add_assoc,← add_one_mul,sub_add_cancel]
private theorem p2_hi {M c g b} (hg : IsNormalizedHeckeEigenform M c g b)
  (ag : ∀ n, n.Coprime 189 → b n = p2_a n) {q : ℕ} (hq : q.Prime) (h3 : q % 3 = 2) (h7 : q ≠ 7) :
  c q = p2_r q:=by
 have p:=p2_cp (n:=q) (by omega) fun d =>
  h7 ((hq.dvd_iff_eq split_prime_seven_factors.1.1.ne_one).mp d)
 have e:=hg.2.2.2.2.2 q 0 hq
 rw [ag _ (sq q ▸ p.mul_left p),p2_a,heckeCoeff7_multiplicative.2.2.2.2.2.2.2.2 q 0 hq,pow_zero,
  zero_add,pow_one,← p2_a,p2_Y,ag q p,p2_u (by omega),hg.2.2.2.1] at e
 exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hq.ne_zero) (by linear_combination e)
private theorem p2_pr {q : ℕ} (h : 2 ≤ q ∧ q < 36 ∧ q % 2 ≠ 0 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0) :
  q.Prime:=Nat.prime_def_minFac.mpr ⟨h.1,by
 by_contra n; have:=Nat.minFac_sq_le_self (by omega) fun p => n (Nat.prime_def_minFac.mp p).2
 have:=(Nat.minFac_prime (by omega : q ≠ 1)).two_le; have d:=Nat.mod_eq_zero_of_dvd q.minFac_dvd
 rcases (by by_contra; have:=Nat.pow_le_pow_left (by omega : 6 ≤ q.minFac) 2; omega :
  q.minFac = 2 ∨ q.minFac = 3 ∨ q.minFac = 4 ∨ q.minFac = 5) with e | e | e | e <;>
  (rw [e] at d; omega)⟩
private theorem p2_m7 {N x F c} (h : IsNormalizedHeckeEigenform N x F c) (S : 7 ∣ N) (n) :
  c (7*n) = c 7*c n:=by
 have P:=split_prime_seven_factors.1.1; have x7:=h.1.1.2.2.2.2 7 fun e => by
  obtain ⟨k,q⟩:=Int.dvd_gcd (dvd_refl (7 : ℤ)) (Int.natCast_dvd_natCast.mpr S)
  rw [e] at q; change (1 : ℕ) = 7*k at q; omega
 have go (n : ℕ) : ∀ k,c (7^(k + 1)*n) = c 7*c (7^k*n):=n.strongRecOn fun n ih k =>
  if z : n = 0 then by rw [z,mul_zero,mul_zero,h.2.2.1,mul_zero]
  else if d : 7 ∣ n then let ⟨m,e⟩:=d; by
   simpa only [e,← mul_assoc,← pow_succ] using ih m (by omega) (k+1)
  else by
   have p:=(P.coprime_iff_not_dvd.mpr d).pow_left
   rw [h.2.2.2.2.1 _ _ (p _),h.2.2.2.2.1 _ _ (p _),← mul_assoc]; congr 1; rcases k with _ | k
   · rw [zero_add,pow_one,pow_zero,h.2.2.2.1,mul_one]
   · simpa only [Nat.cast_ofNat,x7,zero_mul,sub_zero] using h.2.2.2.2.2 7 k P
 simpa only [zero_add,pow_one,pow_zero,one_mul] using go n 0
private noncomputable def p2_dp (F : ℂ → ℂ) (c : ℕ → ℂ) (z):=F z - c 7*F (7*z)
open Complex Real in
private theorem p2_fD {F c} (hF : HasFourierExpansion F c) (mc : ∀ n, c (7 * n) = c 7 * c n) :
  HasFourierExpansion (p2_dp F c) (fun n => if 7 ∣ n then 0 else c n):=fun z hz =>
 ((hF z hz).sub (((show Function.Injective (7 * · : ℕ → ℕ) from fun _ _ =>
   mul_left_cancel₀ (by omega)).hasSum_iff
  (f:=fun n => (if 7 ∣ n then c n else 0)*cexp (2 * π * I*n*z)) fun n h => by
   rw [if_neg fun ⟨k,e⟩ => h ⟨k,e.symm⟩,zero_mul]).mp
  (((hF _ (p2_mi 7 hz)).mul_left _).congr_fun
   fun m => by
   dsimp only [Function.comp_apply]; rw [if_pos ⟨m,rfl⟩,mc,← mul_assoc]; congr 2
   push_cast; ring1))).congr_fun fun _ => by dsimp only; split_ifs <;> ring1
open Complex Real Finset in
private theorem p2_d0 : p2_dp p2_f p2_a I ≠ 0:=fun L => by
 have E:=p2_fD p2_K (p2_m7 p2_fe ⟨27,rfl⟩); have J : 0 < I.im:=I_im.symm ▸ zero_lt_one
 set e:=rexp (-2 * π); have Z:=Real.exp_pos (-2 * π)
 have h4 : 4 ≤ rexp π := by linarith [p2_p3,add_one_le_exp π]
 have O : e ≤ 1/16:=by
  rw [one_div,show e = (rexp π * rexp π)⁻¹ by
   rw [← Real.exp_add,← Real.exp_neg]; exact congrArg rexp (by ring1)]
  exact inv_anti₀ (p2_rp 16)
   ((mul_le_mul h4 h4 (p2_rp 4).le ((p2_rp 4).le.trans h4)).trans' (by norm_num))
 have T:=(E I J).summable; have hz:=L ▸ (E I J).tsum_eq; rw [← T.sum_add_tsum_nat_add 2] at hz
 simp only [sum_range_succ,sum_range_zero,zero_add,dvd_zero,↓reduceIte,zero_mul,
  show ¬ 7 ∣ 1 by omega,p2_Y,one_mul] at hz
 have U:=((summable_nat_add_iff 2).mpr T).norm
 have q:=congrArg norm (eq_neg_of_add_eq_zero_left hz)
 rw [p2_1 1 I,I_im,Nat.cast_one,mul_one,mul_one,← neg_mul,norm_neg] at q
 have V:=q.trans_le ((norm_tsum_le_tsum_norm U).trans (U.tsum_le_tsum (fun m =>
  show _ ≤ e/2*(1/8)^m by
   rw [norm_mul,p2_1,I_im,mul_one,show -(2 * π)*(m+2 : ℕ) = -2 * π + (m+1 : ℕ) *
    (-2 * π) by push_cast; ring1,Real.exp_add,Real.exp_nat_mul]
   exact (mul_le_mul (show ‖if 7 ∣ m+2 then _ else _‖ ≤ (2 : ℝ)*2^(m+2) by
     split_ifs; · rw [norm_zero]; exact mul_nonneg zero_le_two (pow_nonneg zero_le_two _)
     · exact (p2_t _).trans (by exact_mod_cast Nat.mul_le_mul_left 2 (m+2).lt_two_pow_self.le))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Z.le O _) Z.le) (mul_nonneg Z.le
     (pow_nonneg Z.le _)) (mul_nonneg zero_le_two (pow_nonneg zero_le_two _))).trans_eq
    (by rw [show (1/8 : ℝ) = 2*(1/16) by ring1,mul_pow,pow_add,pow_add]; ring1))
  ((summable_geometric_of_lt_one (div_nonneg zero_le_one (p2_rp 8).le) (by norm_num : (1/8 : ℝ) < 1)
   ).mul_left _))); rw [tsum_mul_left,tsum_geometric_of_lt_one (div_nonneg zero_le_one (p2_rp 8).le)
  (by norm_num)] at V
 linarith
open Complex Real in
private theorem p2_fm (M) (md : M ∣ 189) (ml : M < 189) (ch g b)
  (hg : IsNormalizedHeckeEigenform M ch g b) (ag : ∀ n, n.Coprime 189 → b n = p2_a n) : False:=by
 have Q : ch 2 = p2_w:=(p2_hi hg ag Nat.prime_two rfl (by omega)).trans p2_l.2.2.1
 by_cases S : 7 ∣ M; swap
 · simpa only [p2_O.2,one_im,div_eq_zero_iff,p2_X.ne',OfNat.ofNat_ne_zero,or_self] using
    congrArg im (Q.symm.trans ((p2_hp hg.1.1.2.2.2.1
    ((split_prime_seven_factors.1.1.coprime_iff_not_dvd.mpr S).symm.dvd_of_dvd_mul_left
     (show M ∣ 7*27 from md)) 2 1).symm.trans ((p2_hi hg ag (q:=29) (p2_pr (by omega)) rfl
     (by omega)).trans (by rw [Nat.cast_ofNat,← p2_j]; exact p2_l.2.1 : p2_r (29 : ℕ) = 1))))
 have R : M ∣ 63:=by
  obtain ⟨m,rfl⟩:=S; obtain ⟨k,h⟩:=md
  obtain ⟨i,_,rfl⟩:=(Nat.dvd_prime_pow Nat.prime_three).mp (show k ∣ 3^3 from
   ⟨m,mul_left_cancel₀ (by omega : 7 ≠ 0) (by rw [mul_comm k,← mul_assoc,← h]; rfl)⟩)
  rcases i with _ | i
  · omega
  · rw [pow_succ,← mul_assoc] at h; exact ⟨3^i,by omega⟩
 have E:=p2_fD p2_K (p2_m7 p2_fe ⟨27,rfl⟩); have G:=p2_fD hg.2.1 (p2_m7 hg S)
 have H {z} (hz : 0 < z.im) :
   p2_dp g b (z+1/3) - p2_dp g b (z+2/3) = (p2_w - p2_w^2)*p2_dp p2_f p2_a z:=by
  refine (((G _ (by rwa [add_im,div_ofNat_im,one_im,zero_div,add_zero] : 0 < (z+1/3).im)).sub
   (G _ (by rwa [add_im,div_ofNat_im,im_ofNat,zero_div,add_zero] : 0 < (z+2/3).im))).congr_fun
   fun n => ?_).unique
   ((E z hz).mul_left _)
  have ex (s : ℕ) : cexp (2 * π * I*n*(z+s/3)) =
    p2_w^(s*n % 3)*cexp (2 * π * I*n*z):=by
   rw [mul_add,Complex.exp_add,mul_comm,show s*n % 3 = ((s*n : ℤ) % 3).toNat by omega,
    ← p2_P,p2_e]; congr 2; push_cast; ring1
  dsimp only; rw [← mul_sub,show (1 : ℂ)/3 = (1 : ℕ)/3 by rw [Nat.cast_one],
   show (2 : ℂ)/3 = (2 : ℕ)/3 by rw [Nat.cast_ofNat],ex 1,ex 2,one_mul]; split_ifs with h7
  · ring1
  · if h3 : 3 ∣ n then rw [show n % 3 = 0 by omega,show 2*n % 3 = 0 by omega,sub_self,
     p2_H (by omega),mul_zero,zero_mul,mul_zero] else
    rw [ag n (p2_cp h3 h7)]; if h1 : n % 3 = 1 then rw [h1,show 2*n % 3 = 2 by omega]; ring1
    else rw [p2_H h1,zero_mul,zero_mul,mul_zero]
 have p6:=p2_hp hg.1.1.2.2.2.1 R; have A : ch (-41) = 1:=by
  rw [← p6 (-41) 1,show (-41 : ℤ)+1*(63 : ℕ) = 2*(11 : ℕ) from rfl,hg.1.1.2.2.1,Q,
   p2_hi hg ag (p2_pr (by omega)) rfl (by omega),Nat.cast_ofNat,← p2_j,
   show (11 : ℤ) % 7 = 4 from rfl,
   p2_l.2.2.2.2.1,← pow_succ',p2_W]
 have J : 0 < I.im:=I_im.symm ▸ zero_lt_one
 set j:=((441 : ℂ)*I + 1)^(-2 : ℤ); set w:=p2_o (mat2 1 0 441 1) I
 have dn : (441 : ℂ)*I + 1 ≠ 0:=by
  simpa only [mat2,Fin.isValue,↓reduceIte,Fin.reduceEq,Int.cast_ofNat,Int.cast_one] using
   p2_I (p2_sL 441) J
 have B (s : ℤ) (cs : ch (1 - 21*s) = 1) :
   j*p2_dp g b (w+s/3) = p2_dp g b (I+s/3):=by
  have gs (d c : ℕ) (dc : d*c = 7) : j*g (d*(w+s/3)) = g (d*(I+s/3)):=by
   have u:=hg.1.2.2.1 (mat2 (1+147*s) (-49*d*s^2) (63*c) (1 - 147*s))
    ⟨by change (1+147*s)*(1 - 147*s) - -49*d*s^2*(63*c) = 1
        linear_combination 3087*s^2*(by exact_mod_cast dc : (d : ℤ)*c = 7),
     (Int.natCast_dvd_natCast.mpr R).trans ⟨c,rfl⟩⟩ (d*(I+s/3))
    (show 0 < (_ : ℂ).im by have : 0 < d:=by by_contra; rw [show d = 0 by omega] at dc; omega
                            simp [mul_im,div_ofNat_im,this])
   dsimp only [slashTwo,moebiusAct,mat2,Fin.isValue,↓reduceIte,Fin.reduceEq] at u
   push_cast at u; rw [show 63*(c : ℂ)*(d*(I+s/3))+(1 - 147*s) = 441*I+1 by
    linear_combination 63*(I+(s : ℂ)/3)*(by exact_mod_cast dc : (d : ℂ)*c = 7),
    show ch (1 - 147*s) = 1 by
     rw [show (1 - 147*s : ℤ) = 1 - 21*s + -2*s*(63 : ℕ) by omega,p6,cs],
    one_mul] at u; rw [← u]; congr 2
   dsimp only [w,p2_o,moebiusAct,mat2,Fin.isValue,↓reduceIte,Fin.reduceEq]; push_cast
   rw [one_mul,add_zero,eq_div_iff dn,mul_assoc,add_mul,div_mul_cancel₀ _ dn]; ring1
  have g1:=gs 1 7 rfl; have g7:=gs 7 1 rfl; push_cast at g1 g7
  dsimp only [p2_dp]; rw [one_mul,one_mul] at g1; rw [mul_sub,g1,← g7]; ring1
 have C:=congrArg₂ (· - ·) (B 1 (by
  rw [← p6 _ 27,show (1 - 21*1 : ℤ)+27*(63 : ℕ) = -41 * -41 from rfl,
  hg.1.1.2.2.1,A,one_mul])) (B 2 A)
 rw [← mul_sub,Int.cast_one,Int.cast_ofNat,H (p2_n (p2_sL 441) J),H J,mul_left_comm] at C
 have u:=(p2_q (f:=p2_f) (a:=mat2 1 0 378 1) (p2_sL 63) J).symm
 rw [p2_E ((p2_gm ⟨p2_sL 378,⟨2,rfl⟩⟩ (p2_n (p2_sL 63) J)).trans
  (by change eps7 1*_ = p2_f _; rw [eps7_cubic_dirichlet_char.1.1.2.1,one_mul])),p2_63 J,p2_mm,
  (p2_mx rfl rfl rfl rfl : mat2 (1*1+_) (1*0+_) (378*1+_) (378*0+_) =
   mat2 1 0 441 1)] at u
 have u1 : j*p2_f w = p2_w^2*p2_f I:=by simpa only [p2_S,slashTwo,p2_o,mat2,Fin.isValue,
  one_ne_zero,↓reduceIte,Int.cast_ofNat,Int.cast_one,one_mul,zpow_neg,zpow_ofNat,j,w] using u
 have u7 : j*p2_f (7*w) = p2_w^2*p2_f (7*I):=by
  simpa [p2_S,slashTwo,moebiusAct,j,w,p2_o,mat2,← mul_assoc,mul_div_assoc,
   (by norm_num : (63 : ℂ)*7 = 441)] using p2_63 (p2_mi 7 J)
 rw [show j*p2_dp p2_f p2_a w = p2_w^2*p2_dp p2_f p2_a I by
  dsimp only [p2_dp]; linear_combination u1 - p2_a 7*u7] at C
 exact p2_d0 ((mul_eq_zero.mp (show -3*p2_w*p2_dp p2_f p2_a I = 0 by
  linear_combination C+(p2_w^2 - 2*p2_w)*p2_dp p2_f p2_a I*p2_k)).resolve_left
  (mul_ne_zero (by norm_num) fun h => one_ne_zero (p2_W.symm.trans (by rw [h]; ring1))))
open Complex Filter in
private theorem p2_ce {N ch f a} (hf : IsNormalizedHeckeEigenform N ch f a) :
  IsNormalizedHeckeEigenform N (fun u => p2_J (ch u)) (fun t => p2_J (f (-p2_J t)))
   (fun n => p2_J (a n)):=by
 have u {t : ℂ} (h : t ∈ UpperHalfPlaneSet) : -p2_J t ∈ UpperHalfPlaneSet:=by
  change 0 < (-p2_J t).im; rwa [neg_im,p2_J,conj_im,neg_neg]
 let v (g : Matrix (Fin 2) (Fin 2) ℤ):=mat2 (g 0 0) (-g 0 1) (-g 1 0) (g 1 1)
 have w {g} (h : IsSL2Z g) : IsSL2Z (v g):=by change _ - -_ * -_ = 1; rwa [neg_mul_neg]
 have s (g t) : slashTwo (fun z => p2_J (f (-p2_J z))) g t = p2_J (slashTwo f (v g) (-p2_J t)):=by
  dsimp only [p2_J,slashTwo,moebiusAct,v,mat2]; simp only [Fin.isValue,one_ne_zero,↓reduceIte,
   Int.cast_neg,map_mul,map_zpow₀,map_add,map_div₀,map_intCast,conj_conj,neg_mul,mul_neg,neg_neg]
  congr 3; rw [neg_div',neg_add]
 rcases hf with ⟨⟨⟨A,B,D,E,F⟩,H,G,K⟩,L,O,P,Q,R⟩
 refine ⟨⟨⟨A,(congrArg p2_J B).trans (map_one _),fun x y => (congrArg p2_J (D x y)).trans
   (map_mul ..),fun x => congrArg p2_J (E x),fun x h => (congrArg p2_J (F x h)).trans
   (map_zero _)⟩,fun t m => ?_,fun g d t m => (s g t).trans ((congrArg p2_J (G _ ⟨w d.1,
    let ⟨k,e⟩:=d.2; ⟨-k,by change -g 1 0 = _; rw [e,mul_neg]⟩⟩ _ (u m))).trans (map_mul ..)),
  fun g d => let ⟨C,c,y,p,q,r,b⟩:=K _ (w d); ⟨C,c,y,p,q,r,fun t m o => by
   have i : (-p2_J t).im = t.im:=by rw [neg_im,p2_J,conj_im,neg_neg]
   rw [s,p2_J,RingHomIsometric.norm_map,← i]; exact b _ (u m) (i.symm ▸ o)⟩⟩,
  fun t m => (hasSum_conj'.mpr (L _ (u m))).congr_fun fun _ => by
   simp only [p2_J,map_mul,← exp_conj,map_ofNat,conj_ofReal,conj_I,map_natCast,map_neg,conj_conj,
    mul_neg,neg_mul,neg_neg],
  (congrArg p2_J O).trans (map_zero _),(congrArg p2_J P).trans (map_one _),
  fun x y h => (congrArg p2_J (Q x y h)).trans (map_mul ..),
  fun p k h => by simp only [R p k h,map_sub,map_mul,map_natCast]⟩
 have d:=((H _ (u m)).differentiableAt
  ((isOpen_lt continuous_const continuous_im).mem_nhds (u m))).hasDerivAt
 refine (HasDerivAt.differentiableAt (f' := -p2_J (deriv f (-p2_J t))) ?_).differentiableWithinAt
 rw [hasDerivAt_iff_tendsto_slope_zero] at d ⊢
 exact ((continuous_conj.continuousAt.tendsto.comp (d.comp (tendsto_nhdsWithin_iff.mpr
  ⟨by have c : Tendsto (fun z : ℂ => -starRingEnd ℂ z) _ (nhds (-starRingEnd ℂ 0)) :=
       (continuous_neg.comp continuous_conj).tendsto 0
      rw [map_zero,neg_zero] at c; exact c.mono_left nhdsWithin_le_nhds,
   eventually_nhdsWithin_of_forall fun _ => neg_ne_zero.mpr ∘ (map_ne_zero _).mpr⟩))).neg).congr
  fun _ => by simp only [p2_J,smul_eq_mul,Function.comp_apply,map_mul,map_inv₀,map_neg,
   map_sub,map_add,conj_conj,neg_add]; ring1
open MeasureTheory Real Set Filter Complex in
private theorem p2_ry {v} (Y : 0 < v) {a F} (a0 : a 0 = 0) (ab : ∀ n : ℕ,‖a n‖ ≤ 2*n)
  (hF : HasFourierExpansion F a) : IntegrableOn (fun y : ℝ => F (y*I)) (Ioi v) ∧
   HasSum (fun m : ℕ => a (m+1)/(m+1 : ℕ)*(rexp (-2 * π * v) : ℂ)^(m+1))
    (2 * π * ∫ y in Ioi v,F (y*I)):=by
 set q:=rexp (-2 * π * v); let C (m : ℕ):=2 * π * (m + 1 : ℕ)
 have q1 : q < 1:=Real.exp_lt_one_iff.mpr (by
  rw [neg_mul,neg_mul]; exact neg_neg_of_pos (mul_pos two_pi_pos Y))
 have E (m) : IntegrableOn (fun y => rexp (-C m*y)) (Ioi v) ∧
   (∫ y in Ioi v,rexp (-C m*y)) = q^(m+1)/C m:=by
  have h:=neg_neg_of_pos (mul_pos two_pi_pos (Nat.cast_pos.mpr m.succ_pos))
  exact ⟨integrableOn_exp_mul_Ioi h v,(integral_exp_mul_Ioi h v).trans (by
   rw [neg_div_neg_eq,← Real.exp_nat_mul]; congr 2; dsimp [C,q]; ring1)⟩
 let G (m) (y : ℝ):=a (m + 1)*rexp (-C m*y); let M:=volume.restrict (Ioi v)
 have H (m) : AEStronglyMeasurable (G m) M:=(continuous_const.mul (continuous_ofReal.comp
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
 have le (m) : ∀ᵐ y ∂M,‖G m y‖ ≤ 2*(m + 1 : ℕ)*rexp (-C m*y) := .of_forall fun _ => by
  rw [norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (ab _) (Real.exp_nonneg _)
 have K (m):=((E m).1.const_mul _).mono' (H m) (le m)
 have B : Summable fun m => ∫ y in Ioi v,‖G m y‖ := .of_nonneg_of_le
  (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => (integral_mono_ae (K m).norm
   ((E m).1.const_mul _) (le m)).trans_eq (by
   rw [integral_const_mul,(E m).2,pow_succ',← mul_div_assoc]; dsimp only [C]
   rw [mul_right_comm 2 π,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr m.succ_ne_zero)),
    mul_div_right_comm])) ((summable_geometric_of_lt_one (Real.exp_nonneg _) q1).mul_left (q / π))
 have T : ∀ᵐ y ∂M,HasSum (G · y) (F (y*I)):=(ae_restrict_iff' measurableSet_Ioi).mpr
  (.of_forall fun y (h : v < y) => by
   have s:=(hasSum_nat_add_iff' 1).mpr (hF _ (show 0 < (_*I).im by
    rw [mul_I_im,ofReal_re]; exact Y.trans h))
   rw [Finset.sum_range_one,a0,zero_mul,sub_zero] at s
   exact s.congr_fun fun m => by dsimp only [G,C]; rw [ofReal_exp]; congr 2; push_cast
                                 linear_combination -2 * π * (m+1)*y*I_sq)
 have M1:=aestronglyMeasurable_of_tendsto_ae atTop (fun n => Finset.aestronglyMeasurable_fun_sum
  (Finset.range n) fun m _ => H m) (T.mono fun _ h => h.tendsto_sum_nat)
 have F1 : HasFiniteIntegral (fun y : ℝ => F (y*I)) M:=((lintegral_mono_ae (T.mono fun _ h =>
  by dsimp; rw [← h.tsum_eq]; exact enorm_tsum_le_tsum_enorm)).trans_eq ((lintegral_tsum fun m =>
   (H m).enorm).trans (tsum_congr fun m => (ofReal_integral_norm_eq_lintegral_enorm (K m)).symm))
  ).trans_lt (ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) B ▸
   ENNReal.ofReal_lt_top)
 have I0:=hasSum_integral_of_summable_integral_norm K B
 rw [integral_congr_ae (T.mono fun _ h => h.tsum_eq)] at I0
 refine ⟨⟨M1,F1⟩,(I0.mul_left (2*(π : ℂ))).congr_fun fun m => ?_⟩
 dsimp only [G]; rw [integral_const_mul,show (∫ y in Ioi v,((rexp (-C m*y) : ℝ) : ℂ)) =
  ↑(∫ y in Ioi v,rexp (-C m*y)) from integral_ofReal,(E m).2]; dsimp [C]; push_cast
 rw [mul_left_comm (2*_),← mul_div_assoc (2*_),
  mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_pos.ne'))]
 ring1
open MeasureTheory Real Set Complex in
private theorem p2_ci (hz : cmFundamentalPeriod = 0) :
  HasSum (fun m : ℕ => (p2_a (m+1) - p2_c*heckeCoeff7Conj (m+1))/(m+1 : ℕ) *
   (rexp (-2 * π * (Real.sqrt 189)⁻¹) : ℂ)^(m+1)) 0:=by
 unfold cmFundamentalPeriod at hz; rw [integral_const_mul,show eisensteinToComplex (1,2) =
  I*Real.sqrt 3 by unfold eisensteinToComplex omegaComplex; push_cast; ring1] at hz
 have Z : (∫ y in Ioi (0 : ℝ),p2_f (y*I)) = 0:=by
  simpa only [p2_f,mul_eq_zero,I_ne_zero,ofReal_eq_zero,p2_X.ne',pi_pos.ne',OfNat.ofNat_ne_zero,
   or_self,false_or] using hz
 have p0:=p2_rp 189
 set v:=(Real.sqrt 189)⁻¹; have Y:=inv_pos.mpr (sqrt_pos.mpr p0)
 have ys : 189*v^2 = 1:=by rw [inv_pow,sq_sqrt p0.le,mul_inv_cancel₀ p0.ne']
 have h1:=p2_ry Y p2_G p2_t p2_K
 have h2:=p2_ry (a:=heckeCoeff7Conj) Y (by rw [heckeCoeff7Conj,← p2_a,p2_G,map_zero])
  (fun n => RingHomIsometric.norm_map.trans_le (p2_t n)) p2_cf
 let P (u : ℝ):=(189*u)⁻¹; have S:=measurableSet_Ioi (a:=v)
 have D (u) (hu : u ∈ Ioi v) : HasDerivWithinAt P (-(189*u^2)⁻¹) (Ioi v) u :=
  ((((hasDerivAt_id u).const_mul 189).inv (mul_ne_zero p0.ne' (Y.trans hu).ne')).congr_deriv (by
   rw [id,mul_one,neg_div,mul_pow,sq 189,mul_assoc,div_mul_eq_div_div]
   norm_num)).hasDerivWithinAt
 have J : InjOn P (Ioi v):=fun _ _ _ _ e => mul_left_cancel₀ p0.ne' (inv_inj.mp e)
 have L : P '' Ioi v = Ioo 0 v:=Set.ext fun y =>
  ⟨fun ⟨u,(h : v < u),e⟩ => e ▸ ⟨inv_pos.mpr (mul_pos p0 (Y.trans h)),
    (inv_lt_iff_one_lt_mul₀ (mul_pos p0 (Y.trans h))).mpr
     (by linarith [mul_lt_mul_of_pos_right h Y,sq v])⟩,
   fun ⟨p,l⟩ => ⟨P y,by rw [mem_Ioi,show P y = 1/_ from (one_div _).symm,
    lt_div_iff₀ (mul_pos p0 p)]; linarith [mul_lt_mul_of_pos_right l Y,sq v],
    by dsimp [P]; rw [mul_inv,inv_inv,← mul_assoc,inv_mul_cancel₀ p0.ne',one_mul]⟩⟩
 have U (u) (hu : u ∈ Ioi v) : |-(189*u^2)⁻¹| • p2_f (P u*I) = -p2_c*p2_F (u*I):=by
  have up:=Y.trans hu; have uc:=ofReal_ne_zero.mpr up.ne'
  rw [real_smul,abs_neg,abs_of_pos (inv_pos.mpr (mul_pos p0 (sq_pos_of_pos up))),
   show ((P u : ℝ) : ℂ)*I = -1/(189*(u*I)) by
    simp only [P,ofReal_inv,ofReal_mul,ofReal_ofNat,div_eq_mul_inv,mul_inv,inv_I]; ring1,
   p2_al (by rw [mul_I_im,ofReal_re]; exact up)]; push_cast; rw [mul_pow,I_sq]
  linear_combination -p2_c*p2_F (u*I) *
   inv_mul_cancel₀ (mul_ne_zero (OfNat.ofNat_ne_zero (R:=ℂ) 189) (pow_ne_zero 2 uc))
 rw [← Ioc_union_Ioi_eq_Ioi Y.le,setIntegral_union Ioc_disjoint_Ioi_same S
   ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp (L ▸
    (integrableOn_image_iff_integrableOn_abs_deriv_smul S D J _).mpr
     (IntegrableOn.congr_fun (h2.1.const_mul _) (fun u h => (U u h).symm) S))) h1.1,
  ← setIntegral_congr_set Ioo_ae_eq_Ioc,← L,integral_image_eq_integral_abs_deriv_smul S D J _,
  setIntegral_congr_fun S U,integral_const_mul] at Z
 rw [show (0 : ℂ) = 2 * π * (∫ y in Ioi v,p2_f (y*I)) +
  -p2_c*(2 * π * ∫ y in Ioi v,p2_F (y*I)) by linear_combination -2*(π : ℂ)*Z]
 exact (h1.2.add (h2.2.mul_left (-p2_c))).congr_fun fun _ => by ring1
open Real Complex Finset in
private theorem p2_cm : cmFundamentalPeriod ≠ 0:=fun hz => by
 have p4 (x) (h : 0 ≤ 1 + x/4) : (1 + x/4)^4 ≤ rexp x:=by
  simpa only [← Real.exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ x (OfNat.ofNat_ne_zero 4)]
   using
   pow_le_pow_left₀ h ((add_comm _ _).trans_le (add_one_le_exp (x/4))) 4
 set s:=Real.sqrt 189; have sp : 0 < s:=sqrt_pos.mpr (p2_rp 189)
 set q:=rexp (-2 * π * s⁻¹); have qp:=Real.exp_pos (-2 * π * s⁻¹)
 have q1 : 1/2 < q:=(by norm_num : (1/2 : ℝ) < _).trans_le ((p4 (-16/27) (by norm_num)).trans
  (Real.exp_le_exp.mpr (by
   have : 27/2 < s:=(lt_sqrt (div_nonneg (p2_rp 27).le zero_le_two)).mpr (by norm_num)
   rw [← div_eq_mul_inv,le_div_iff₀ sp]; linarith [pi_le_four])))
 have q2 : q < 2/3:=by
  rw [show q = (rexp (2 * π / s))⁻¹ by rw [← Real.exp_neg]; exact congrArg rexp (by ring1),
   inv_lt_comm₀ (Real.exp_pos _) (div_pos two_pos three_pos),inv_div]
  exact (by norm_num : (3/2 : ℝ) < (1+3/7/4)^4).trans_le ((p4 _ (by norm_num)).trans
   (Real.exp_le_exp.mpr
   ((le_div_iff₀ sp).mpr (by
    linarith [p2_p3,(sqrt_lt' (p2_rp 14)).mpr (by norm_num : (189 : ℝ) < 14^2)]))))
 let t (m : ℕ):=(p2_a (m + 1) - p2_c*heckeCoeff7Conj (m + 1))/(m + 1 : ℕ)*(q : ℂ)^(m + 1)
 have h3 : HasSum (fun k => t (3*k)) 0:=((show Function.Injective (3 * · : ℕ → ℕ) from
  fun _ _ => mul_left_cancel₀ (by omega)).hasSum_iff (f:=t) fun m h => by
   dsimp only [t]; rw [heckeCoeff7Conj,← p2_a,p2_H fun r => h ⟨m/3,by change 3*_ = m; omega⟩,
    map_zero,mul_zero,sub_zero,zero_div,zero_mul]).mpr (p2_ci hz)
 have N (m) : ‖t m‖ ≤ 2 * ‖p2_a (m + 1)‖ / (m + 1 : ℕ)*(2/3)^(m + 1):=by
  dsimp only [t]; rw [norm_mul,norm_div,norm_pow,norm_real,Real.norm_of_nonneg qp.le,
   Complex.norm_natCast]
  exact mul_le_mul (div_le_div_of_nonneg_right ((norm_sub_le ..).trans (by
   rw [norm_mul,p2_gp.2.1,one_mul,heckeCoeff7Conj,RingHomIsometric.norm_map,← p2_a,two_mul]))
    m.succ.cast_nonneg)
   (pow_le_pow_left₀ qp.le q2.le _) (pow_nonneg qp.le _)
   (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) m.succ.cast_nonneg)
 have h0:=h3.tsum_eq; rw [← h3.summable.sum_add_tsum_nat_add 2,sum_range_succ,sum_range_succ,
  sum_range_zero,zero_add,add_assoc] at h0
 have t1 : 3/4 < ‖t 0‖ := by
  rw [show t 0 = (1 - p2_c)*q by dsimp only [t]; rw [zero_add,heckeCoeff7Conj,← p2_a,p2_Y,
   map_one,mul_one,Nat.cast_one,div_one,pow_one],norm_mul,
   norm_real,
   Real.norm_of_nonneg qp.le,(by ring1 : (3/4 : ℝ) = 3/2*(1/2))]
  exact mul_lt_mul'' p2_gp.2.2 q1 (div_nonneg three_pos.le zero_le_two) (half_pos zero_lt_one).le
 have c4 : p2_a 4 = -2*p2_w:=by
  have m:=heckeCoeff7_multiplicative; have h:=m.2.2.2.2.2.2.2.2 2 0 Nat.prime_two
  rw [zero_add,pow_one,pow_zero,m.2.2.2.2.1,m.2.2.2.1,Nat.cast_ofNat,p2_u (by omega),
   p2_l.2.2.1] at h; exact h.trans (by ring1)
 have t4 : ‖t 3‖ ≤ (2/3)^4:=(N 3).trans_eq (by norm_num [c4,p2_wn])
 have r0:=pow_nonneg (div_nonneg zero_le_two (p2_rp 3).le) 3
 have r1 : (2/3 : ℝ)^3 < 1:=by norm_num
 have sm:=(h3.summable.comp_injective (i:=(· + 2)) fun _ _ => Nat.add_right_cancel).norm
 have c7:=pow_nonneg (div_nonneg zero_le_two (p2_rp 3).le) 7
 have tl : ‖∑' k,t (3*(k + 2))‖ ≤ ∑' k : ℕ,4*(2/3)^7*((2/3)^3)^k :=
  (norm_tsum_le_tsum_norm sm).trans (sm.tsum_le_tsum (fun k => (N _).trans (by
   have d : 2 * ‖p2_a (7+3*k)‖ / (7+3*k : ℕ) ≤ 4:=(div_le_iff₀ (Nat.cast_pos.mpr
    (by omega))).mpr (by linarith [p2_t (7+3*k)])
   rw [show 3*(k+2)+1 = 7+3*k by omega,pow_add,pow_mul,← mul_assoc]
   exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d c7) (pow_nonneg r0 k)))
   ((summable_geometric_of_lt_one r0 r1).mul_left _))
 rw [tsum_mul_left,tsum_geometric_of_lt_one r0 r1] at tl
 rw [eq_neg_of_add_eq_zero_left h0,norm_neg] at t1
 have ub:=(norm_add_le (t 3) _).trans (add_le_add t4 tl); linarith
/-- The Hecke theta series `heckeTheta7` is a weight-`2` newform of exact minimal level `189` and
cubic Nebentypus `eps_7` on `Gamma_0(189)`. -/
theorem heckeTheta7_newform :
    IsWeightTwoNewform 189 eps7 heckeTheta7 heckeCoeff7 := by
  exact ⟨p2_fe, p2_fm⟩

/-- The conjugate Hecke theta series `heckeTheta7Conj` is a weight-`2` newform of exact minimal
level `189` and cubic Nebentypus `conj(eps_7)` on `Gamma_0(189)`. -/
theorem heckeTheta7Conj_newform :
    IsWeightTwoNewform 189 (fun u : ℤ => starRingEnd ℂ (eps7 u))
      heckeTheta7Conj heckeCoeff7Conj := by
  exact ⟨(funext p2_fc : heckeTheta7Conj = _) ▸ p2_ce p2_fe, fun M d l _ _ _ g a =>
   p2_fm M d l _ _ _ (p2_ce g) fun n h => by
    have c := congrArg p2_J (a n h); rwa [heckeCoeff7Conj, p2_J, Complex.conj_conj] at c⟩

/-- Cubic translation eigenrelation `f_psi(tau + 1 / 3) = omega * f_psi(tau)` and its
Atkin--Lehner-conjugate `Gamma_0(63)` slash symmetry
`(f_psi |_2 [[1, 0], [63, 1]])(tau) = omega^2 * f_psi(tau)`. -/
theorem heckeTheta7_shift_and_gamma0_63 :
    (∀ tau ∈ UpperHalfPlaneSet,
      heckeTheta7 (tau + (1 : ℂ) / 3) = omegaComplex * heckeTheta7 tau) ∧
    ∀ tau ∈ UpperHalfPlaneSet,
      slashTwo heckeTheta7 (mat2 1 0 63 1) tau = omegaComplex ^ 2 * heckeTheta7 tau := by
  exact ⟨fun _ => p2_sf p2_K fun _ => p2_H, fun _ => p2_63⟩

/-- Nonvanishing of the fundamental CM period `Omega = cmFundamentalPeriod` (equivalently
`L(f_psi, 1) != 0`), established quantitatively via the Atkin--Lehner involution `W_189` at
`y_0 = 1 / sqrt(189)`. -/
theorem cmFundamentalPeriod_ne_zero :
    cmFundamentalPeriod ≠ 0 := by
  exact p2_cm

private def p3_am := UpperHalfPlaneSet
private def p3_v := IsWeightTwoCuspForm
private noncomputable def p3_e := heckeTheta7
private noncomputable def p3_p := cmFundamentalPeriod
private noncomputable def p3_b := eisensteinToComplex
private def p3_i := eisensteinMul
private def p3_J := eisensteinAdd
private theorem p3_w {a b : ℤ} : a % b = 0 → b ∣ a := Int.dvd_of_emod_eq_zero
private theorem p3_H {a b : ℤ} (h : a ∣ b) (c : ℤ) : a ∣ c * b := dvd_mul_of_dvd_right h c
private theorem p3_K {a b : ℤ} (h : a ∣ b) (c : ℤ) : a ∣ b * c := dvd_mul_of_dvd_left h c
private theorem p3_6 {a b c : ℝ} : a ≤ b → 0 ≤ c → c * a ≤ c * b := mul_le_mul_of_nonneg_left
private theorem p3_n (a b : Bool) : ((a && b) = true) = (a = true ∧ b = true) := Bool.and_eq_true a
  b
private theorem p3_7 {p q : ℕ} : p.Prime → q.Prime → (p ∣ q ↔ p = q) := Nat.prime_dvd_prime_iff_eq
private theorem p3_s {α} [BEq α] [LawfulBEq α] {a b : α} : (a == b) = true ↔ a = b := beq_iff_eq
private theorem p3_L {a : ℝ} : MeasurableSet (Set.Ioi a) := measurableSet_Ioi
open Complex in
private noncomputable def p3_a (x y : ℝ) : ℂ := x+y*I
open Complex MeasureTheory Set in
private noncomputable def p3_o (f : ℂ → ℂ) (r : ℚ) : ℂ :=
 ∫ y in Ioi (0:ℝ),I*f ((r:ℂ)+y*I)
private noncomputable def p3_j (f : ℂ → ℂ) : Option ℚ → ℂ
 | none=>0
 | some r=>p3_o f r
private def p3_f (g : Matrix (Fin 2) (Fin 2) ℤ) : Option ℚ → Option ℚ
 | none=>if g 1 0=0 then none else some (g 0 0/g 1 0)
 | some r=>if (g 1 0:ℚ)*r+g 1 1=0 then none
  else some ((g 0 0*r+g 0 1)/(g 1 0*r+g 1 1))
private def p3_h (a b : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
 mat2 (a 0 0*b 0 0+a 0 1*b 1 0) (a 0 0*b 0 1+a 0 1*b 1 1)
  (a 1 0*b 0 0+a 1 1*b 1 0) (a 1 0*b 0 1+a 1 1*b 1 1)
private theorem p3_8 {a b} (h1 : IsSL2Z a) (h2 : IsSL2Z b) : IsSL2Z (p3_h a b) := by
 unfold IsSL2Z p3_h mat2 at *;simp only[Fin.isValue,↓reduceIte,one_ne_zero]
 linear_combination (b 0 0*b 1 1-b 0 1*b 1 0)*h1+h2
private theorem p3_bh (r : ℚ) : r.num * Int.gcdA r.num r.den - -Int.gcdB r.num r.den * r.den = 1 :=
  by
 have h:=Int.gcd_eq_gcd_ab r.num r.den
 rw[show (Int.gcd r.num r.den:ℤ)=1 by exact_mod_cast r.reduced] at h;linarith
private theorem p3_aR (x : ℝ) {y} (hy : 0 < y) : p3_a x y ∈ p3_am := by
 change 0<(p3_a x y).im;simp[p3_a,hy]
private theorem p3_aS {a b x : ℝ} (hx : x ∈ Set.uIoc a b) : |x - a| ≤ |b - a| := by
 rcases Set.mem_uIoc.mp hx with ⟨_,_⟩ | ⟨_,_⟩ <;>
  [rw[abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)];
   rw[abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]] <;> linarith
open Complex in
private theorem p3_aT {g} (hg : IsSL2Z g) (z : ℂ) :
 (moebiusAct g z).im = z.im / normSq (g 1 0 * z + g 1 1) := by
 have hd:(g 0 0:ℝ)*g 1 1-g 0 1*g 1 0=1:=by exact_mod_cast hg
 unfold moebiusAct;rw[div_im,←sub_div];congr 1
 simp only[add_re,add_im,mul_re,mul_im,intCast_re,intCast_im,zero_mul,sub_zero,add_zero]
 linear_combination z.im*hd
private theorem p3_aU {N ch f} (hf : p3_v N ch f) :
 ∃ C c y0, 0 < C ∧ 0 < c ∧ 0 < y0 ∧ ∀ z : ℂ, y0 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-c * z.im) := by
 obtain⟨C,c,y0,hC,hc,hy0,hb⟩:=hf.2.2.2 (mat2 1 0 0 1) (by simp[IsSL2Z,mat2])
 exact⟨C,c,y0,hC,hc,hy0,fun z hz=>by
  simpa[slashTwo,moebiusAct,mat2] using hb z (hy0.trans_le hz) hz⟩
open Complex in
private theorem p3_aV {N ch f} (hf : p3_v N ch f) (r : ℚ) (K : ℝ)
 (hK : 0 ≤ K) : ∃ B y1, 0 < B ∧ 0 < y1 ∧ ∀ x y : ℝ, 0 < y → y ≤ y1 → |x - r| ≤ K * y →
  ‖f (p3_a x y)‖ ≤ B * y := by
 let u:=r.num;let v:ℤ:=r.den;let b:=Int.gcdA u v;let a:=-Int.gcdB u v
 have vP:(0:ℝ)<v:=Nat.cast_pos.mpr r.pos;have hd:=p3_bh r
 have hdC:(u:ℂ)*b-a*v=1:=by exact_mod_cast hd
 obtain⟨C,c,y0,hC,hc,hy0,hb⟩:=hf.2.2.2 (mat2 u a v b) (by simpa[IsSL2Z,mat2,u,v,a,b] using hd)
 let M:ℝ:=v^2*(K^2+1);have hM:0<M:=mul_pos (sq_pos_of_pos vP) (by linarith [sq_nonneg K])
 let c1:=c/M;have W:0<c1:=div_pos hc hM
 have dC:0<(v:ℝ)^2*c1^3:=mul_pos (sq_pos_of_pos vP) (pow_pos W 3)
 refine⟨6*C/(v^2*c1^3),(M*y0)⁻¹,div_pos (mul_pos (by norm_num) hC) dC,
  inv_pos.mpr (mul_pos hM hy0),fun x y hy yI cO=>?_⟩
 let w:=p3_a x y;let D:ℂ:=-v*w+u
 have nS:normSq D=v^2*((x-r)^2+y^2):=by
  have hu:(u:ℂ)=v*((r:ℝ):ℂ):=by
   exact_mod_cast
    (by rw[←Rat.num_div_den r];push_cast;exact (mul_div_cancel₀ _ vP.ne').symm:(u:ℝ)=v*r)
  rw[show D=p3_a (-v*(x-r)) (-v*y) by
   simp only[D,w,p3_a,hu];push_cast;ring,p3_a,normSq_add_mul_I];ring1
 have nP:0<normSq D:=nS▸mul_pos (sq_pos_of_pos vP) (by linarith [sq_nonneg (x-r),sq_pos_of_pos hy])
 have hDn:D≠0:=normSq_pos.mp nP;let z:=moebiusAct (mat2 b (-a) (-v) u) w
 have zG:(M*y)⁻¹≤z.im:=by
  have:(x-r)^2≤(K*y)^2:=by
   rw[←sq_abs (x-r),←sq_abs (K*y),abs_of_nonneg (mul_nonneg hK hy.le)]
   exact pow_le_pow_left₀ (abs_nonneg _) cO 2
  rw[show z.im=y/normSq D by
   simpa[z,D,w,p3_a,mat2] using p3_aT (g:=mat2 b (-a) (-v) u) (by simp[IsSL2Z,mat2];linarith) w,
   inv_eq_one_div,div_le_div_iff₀ (mul_pos hM hy) nP]
  have hD : normSq D ≤ M * y ^ 2 := by
   rw [nS]; dsimp only [M]
   have := mul_le_mul_of_nonneg_left ‹(x - r) ^ 2 ≤ (K * y) ^ 2› (sq_nonneg (v : ℝ)); linarith
  linarith
 have yL:y0≤z.im:=((le_inv_comm₀ hy0 (mul_pos hM hy)).mpr (by
  simpa[mul_inv,mul_comm,mul_left_comm,hM.ne'] using p3_6 yI hM.le)).trans zG
 have lE:=hb z (hy0.trans_le yL) yL
 rw[show slashTwo f (mat2 u a v b) z=D^2*f w by
  have hz:z=(b*w-a)/D:=by simp[z,D,moebiusAct,mat2,sub_eq_add_neg]
  have e1:(v:ℂ)*z+b=D⁻¹:=by rw[hz,inv_eq_one_div];field_simp;linear_combination hdC
  have e2:(u:ℂ)*z+a=w/D:=by rw[hz];field_simp;linear_combination w*hdC
  simp only[slashTwo,moebiusAct,mat2,Fin.isValue,↓reduceIte,one_ne_zero,e1,e2,inv_zpow',neg_neg,
    zpow_ofNat];field_simp,norm_mul,norm_pow] at lE
 have ht:=(div_pos W hy).le;have h4:=Real.sum_le_exp_of_nonneg ht 4
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial] at h4
 have h4':(c1/y)^3/6≤Real.exp (c1/y):=by linarith [sq_nonneg (c1/y),pow_nonneg ht 3]
 have eX:Real.exp (-c*z.im)≤6*y^3/c1^3:=(Real.exp_le_exp.mpr (show -c*z.im≤-(c1/y) by
  have:=p3_6 zG hc.le;have:c*(M*y)⁻¹ = c1/y:=by simp only[c1,div_eq_mul_inv,mul_inv];ring1
  linarith)).trans (by
  rw[Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (div_pos (mul_pos (by norm_num) (pow_pos hy 3))
   (pow_pos W 3))];rw[inv_div,div_div,mul_comm 6,←div_div,←div_pow];simpa only[c1,div_div] using
     h4')
 have h2:=mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
  (show (v:ℝ)^2*y^2≤‖D‖ ^ 2 by
   rw [← normSq_eq_norm_sq, nS]
   have := mul_nonneg (sq_nonneg (v : ℝ)) (sq_nonneg (x - r)); linarith)
  (norm_nonneg _)).trans (lE.trans (p3_6 eX hC.le))) (pow_pos W 3).le
 rw[show C*(6*y^3/c1^3)*c1^3=6*C*y*y^2 by field_simp] at h2;rw[div_mul_eq_mul_div,le_div_iff₀ dC]
 exact le_of_mul_le_mul_right (by linarith:_*y^2≤6*C*y*y^2) (sq_pos_of_pos hy)
open Complex Set in
private theorem p3_an {N ch f} (hf : p3_v N ch f) (x : ℝ) :
 ContinuousOn (fun y : ℝ => I * f (p3_a x y)) (Ioi 0) :=
 continuousOn_const.mul (hf.2.1.continuousOn.comp
  (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
  fun _=>p3_aR x)
open Complex MeasureTheory Set in
private theorem p3_ao {N ch f} (hf : p3_v N ch f) (x : ℝ) {e} (he : 0 < e) :
 IntegrableOn (fun y : ℝ => I * f (p3_a x y)) (Ioi e) := by
 obtain⟨C,c,y0,_,hc,_,hI⟩:=p3_aU hf;let m:=max e y0
 exact ((((p3_an hf x).mono fun _ hy=>he.trans_le hy.1).integrableOn_compact
  (isCompact_Icc (b:=m))).union
  (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) m).const_mul C).mono'
   (((p3_an hf x).mono fun _ (hy:m<_) =>
    he.trans_le ((le_max_left _ _).trans hy.le)).aestronglyMeasurable p3_L)
   (by
    filter_upwards[ae_restrict_mem p3_L] with y (hy:m<y)
    simpa[p3_a] using hI (p3_a x y) (by simp[p3_a,(le_max_right _ _).trans hy.le])))).mono_set
  fun y (hy:e<y)=>(le_or_gt y m).imp (⟨hy.le,·⟩) id
open Complex MeasureTheory Set in
private theorem p3_M {N ch f} (hf : p3_v N ch f) (r : ℚ) :
 IntegrableOn (fun y : ℝ => I * f ((r : ℂ) + y * I)) (Ioi 0) := by
 obtain⟨B,y1,hB,yI,bD⟩:=p3_aV hf r 0 le_rfl;rw[←Ioc_union_Ioi_eq_Ioi yI.le]
 refine IntegrableOn.union ((integrableOn_const (μ:=volume) (C:=B*y1)
   (hs:=measure_Ioc_lt_top.ne)).mono'
  (by
   simpa[p3_a] using ((p3_an hf r).mono fun _ (hy:_∈Ioc 0 y1) =>
    hy.1).aestronglyMeasurable measurableSet_Ioc) (by
    filter_upwards[ae_restrict_mem measurableSet_Ioc] with y hy
    have h:=bD r y hy.1 hy.2 (by simp);simp only[p3_a,ofReal_ratCast] at h
    rw[norm_mul,norm_I,one_mul];exact h.trans (p3_6 hy.2 hB.le)))
  (by simpa[p3_a] using p3_ao hf r yI)
open Complex MeasureTheory in
private theorem p3_9 {N ch f} (hf : p3_v N ch f) (r : ℚ) :
 normalizedPeriod f r = 2 * Real.pi * I * (p3_o f 0 - p3_o f r) := by
 unfold normalizedPeriod p3_o;congr 1;simpa[mul_sub] using integral_sub (p3_M hf 0) (p3_M hf r)
open Complex MeasureTheory Filter Set intervalIntegral in
private theorem p3_aW {N ch f} (hf : p3_v N ch f) (x1 x2 : ℝ) {e}
 (he : 0 < e) : (∫ x in x1..x2, f (p3_a x e)) =
  (∫ y in Ioi e, I * f (p3_a x1 y)) - ∫ y in Ioi e, I * f (p3_a x2 y) := by
 obtain⟨C,c,y0,_,hc,_,hI⟩:=p3_aU hf
 have hT:Tendsto (fun R:ℝ=>∫ x in x1..x2,f (p3_a x R)) atTop (nhds 0) :=
  squeeze_zero_norm' (by
   filter_upwards[eventually_ge_atTop y0] with R hR
   exact norm_integral_le_of_norm_le_const fun x _=>by
    simpa[p3_a] using hI (p3_a x R) (by
     simp[p3_a,hR]))
   (by
    simpa using ((Real.tendsto_exp_atBot.comp
     (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)).const_mul C).mul_const _)
 have hr:=(hT.add (intervalIntegral_tendsto_integral_Ioi e (p3_ao hf x1 he)
  tendsto_id)).sub (intervalIntegral_tendsto_integral_Ioi e (p3_ao hf x2 he) tendsto_id)
 rw[zero_add] at hr;refine tendsto_nhds_unique tendsto_const_nhds (hr.congr' ?_)
 filter_upwards[eventually_gt_atTop e] with R hR
 have hb:=integral_boundary_rect_eq_zero_of_differentiableOn f (p3_a x1 e) (p3_a x2 R)
  (hf.2.1.mono fun w hw=>by
   have hi:w.im∈uIcc e R:=by simpa[p3_a] using hw.2
   exact he.trans_le ((uIcc_of_le hR.le▸hi).1))
 simp only[p3_a,add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,mul_zero,
  mul_one,sub_zero,add_zero,zero_add,smul_eq_mul,←intervalIntegral.integral_const_mul] at hb
 dsimp only[id,p3_a];linear_combination -hb
open Complex MeasureTheory Filter Set intervalIntegral in
private theorem p3_aD {N ch f} (hf : p3_v N ch f) (r : ℚ) :
 Tendsto (fun e : ℝ => ∫ y in Ioi e, I * f ((r : ℂ) + y * I))
  (nhdsWithin 0 (Ioi 0)) (nhds (p3_o f r)) := by
 obtain⟨B,y1,hB,yI,bD⟩:=p3_aV hf r 0 le_rfl;have hi:=p3_M hf r
 have sM:Tendsto (fun e:ℝ=>∫ y in Ioc 0 e,I*f ((r:ℂ)+y*I))
  (nhdsWithin 0 (Ioi 0)) (nhds 0):=squeeze_zero_norm' (by
  filter_upwards[inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds yI)] with e ⟨he0,he1⟩
  change ‖∫ y in Ioc 0 e,I*f ((r:ℂ)+y*I)‖≤B*y1 * |e-0|
  rw[←integral_of_le he0.le];refine norm_integral_le_of_norm_le_const fun y hy=>?_
  rw[uIoc_of_le he0.le] at hy;have h:=bD r y hy.1 (hy.2.trans he1.le) (by simp)
  simp only[p3_a,ofReal_ratCast] at h
  rw[norm_mul,norm_I,one_mul];exact h.trans (p3_6 (hy.2.trans he1.le) hB.le))
  (by simpa using ((continuous_abs.const_mul (B*y1)).tendsto 0).mono_left nhdsWithin_le_nhds)
 refine (by simpa using tendsto_const_nhds.sub sM:Tendsto (fun e=>p3_o f r-_) _ _).congr' ?_
 filter_upwards[self_mem_nhdsWithin] with e (he:0<e)
 exact (eq_sub_of_add_eq' (by
  rw[←setIntegral_union Ioc_disjoint_Ioi_same p3_L
   (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi he.le)),
   Ioc_union_Ioi_eq_Ioi he.le];rfl)).symm
open Complex MeasureTheory Set in
private noncomputable def p3_u (f : ℂ → ℂ) (w : ℂ) : ℂ :=
 -(∫ y in Ioi w.im,I*f (p3_a w.re y))
open Complex MeasureTheory Set intervalIntegral in
private theorem p3_bJ {N ch f} (hf : p3_v N ch f) {w}
 (hw : w ∈ p3_am) : HasDerivAt (p3_u f) (f w) w := by
 have wY:0<w.im:=hw
 have sP : ∀ (x:ℝ) {a b},0<a → a≤b→(∫ y in Ioi a,I*f (p3_a x y)) =
  (∫ y in a..b,I*f (p3_a x y)) + ∫ y in Ioi b,I*f (p3_a x y):=fun x {_ _} ha aB=>by
  have hi:=p3_ao hf x ha
  rw[integral_of_le aB,←Ioc_union_Ioi_eq_Ioi aB,setIntegral_union Ioc_disjoint_Ioi_same
   p3_L (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi aB))]
 rw[hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff];intro e he
 obtain⟨d0,hd0,hbl⟩:=Metric.continuousAt_iff.mp ((hf.2.1.continuousOn w hw).continuousAt
  ((isOpen_lt continuous_const continuous_im).mem_nhds hw)) (e/2) (half_pos he)
 let d:=min (d0/2) (w.im/2)
 filter_upwards[Metric.ball_mem_nhds (0:ℂ) (lt_min (half_pos hd0) (half_pos wY))] with h hh
 rw[Metric.mem_ball,dist_zero_right] at hh;have hr : |h.re| < d:=(abs_re_le_norm h).trans_lt hh
 have hi : |h.im| < d:=(abs_im_le_norm h).trans_lt hh
 have y2:0<w.im+h.im:=by linarith [min_le_right (d0/2) (w.im/2),neg_lt_of_abs_lt hi]
 let m:=p3_a (w.re+h.re) w.im;have hm:m.re=w.re+h.re∧m.im=w.im:=by simp[m,p3_a]
 have hv:p3_u f (w+h)-p3_u f m =
  ∫ y in w.im..(w.im+h.im),I*f (p3_a (w.re+h.re) y):=by
  unfold p3_u;rw[hm.1,hm.2,add_re,add_im];rcases le_total w.im (w.im+h.im) with hl | hl
  · linear_combination sP (w.re+h.re) wY hl
  · rw[integral_symm];linear_combination -(sP (w.re+h.re) y2 hl)
 have hO:p3_u f m-p3_u f w = ∫ x in w.re..(w.re+h.re),f (p3_a x w.im):=by
  unfold p3_u;rw[hm.1,hm.2];linear_combination -(p3_aW hf w.re (w.re+h.re) wY)
 have iV:=((p3_an hf (w.re+h.re)).mono fun _ hy=>(mem_uIcc.mp hy).elim
  (fun a=>wY.trans_le a.1) fun a=>y2.trans_le a.1).intervalIntegrable (μ:=volume) (a:=w.im)
    (b:=w.im+h.im)
 have iH:IntervalIntegrable (fun x=>f (p3_a x w.im)) volume w.re (w.re+h.re) :=
  (hf.2.1.continuousOn.comp_continuous (continuous_ofReal.add continuous_const)
   fun x=>p3_aR x wY).intervalIntegrable w.re (w.re+h.re)
 rw[show p3_u f (w+h)-p3_u f w-h • f w =(∫ y in w.im..(w.im+h.im),I*(f (p3_a (w.re+h.re) y)-f w)) +
  ∫ x in w.re..(w.re+h.re),(f (p3_a x w.im)-f w) by
  simp_rw[mul_sub];rw[integral_sub iV intervalIntegrable_const,
   integral_sub iH intervalIntegrable_const,intervalIntegral.integral_const,
   intervalIntegral.integral_const]
  simp only[add_sub_cancel_left,smul_eq_mul,real_smul]
  linear_combination hv+hO-(re_add_im h).symm*f w]
 have bL : ∀ x y,|x-w.re| < d→|y-w.im|≤|h.im|→‖f (p3_a x y)-f w‖≤e/2 :=
  fun x y hx hy=>dist_eq_norm (f (p3_a x y)) (f w)▸(hbl (by
   rw[dist_eq_norm,show p3_a x y-w=p3_a (x-w.re) (y-w.im) by
    simp only[p3_a];push_cast;linear_combination re_add_im w]
   refine (norm_add_le _ _).trans_lt ?_
   simp only[norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one]
   linarith [min_le_left (d0/2) (w.im/2)])).le
 refine (norm_add_le _ _).trans ((add_le_add
  (by
   simpa using norm_integral_le_of_norm_le_const (C:=e/2) fun y hy=>by
    simpa using bL _ y (by simpa) (by simpa using p3_aS hy))
  (by
   simpa using norm_integral_le_of_norm_le_const (C:=e/2) fun x hx =>
    bL x _ (lt_of_le_of_lt (by simpa using p3_aS hx) hr) (by simp))).trans ?_)
 simp only [add_sub_cancel_left]
 linarith [mul_le_mul_of_nonneg_left (abs_im_le_norm h) he.le,
  mul_le_mul_of_nonneg_left (abs_re_le_norm h) he.le]
open MeasureTheory Filter Set in
private theorem p3_bK {N ch f} (hf : p3_v N ch f) {z : ℝ → ℂ} {l : Filter ℝ}
 (hz : Tendsto (fun t => (z t).im) l atTop) : Tendsto (fun t => p3_u f (z t)) l (nhds 0) := by
 obtain⟨C,c,y0,_,hc,hy0,hI⟩:=p3_aU hf
 refine squeeze_zero_norm' ?_ (by
  simpa using (((Real.tendsto_exp_atBot.comp
   (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)).comp hz).neg.div_const
    (-c)).const_mul C)
 filter_upwards[hz.eventually (eventually_ge_atTop y0)] with t ht
 exact (norm_neg _).trans_le ((norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
  (p3_ao hf (z t).re (hy0.trans_le ht)).norm
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) (z t).im).const_mul C) p3_L
  fun y (hy:(z t).im<y)=>by
   simpa[p3_a] using hI (p3_a (z t).re y) (by
    simp[p3_a,ht.trans hy.le])).trans_eq
  (by
   rw[integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hc)];simp only[neg_mul,
    div_neg];ring1)))
open Complex MeasureTheory Filter Set intervalIntegral in
private theorem p3_bL {N ch f} (hf : p3_v N ch f) (q : ℚ) (K : ℝ) (hK : 0 ≤ K)
 {z : ℝ → ℂ} {l : Filter ℝ} (hp : ∀ᶠ t in l, 0 < (z t).im)
 (hi : Tendsto (fun t => (z t).im) l (nhds 0)) (hc : ∀ᶠ t in l, |(z t).re - q| ≤ K * (z t).im) :
 Tendsto (fun t => p3_u f (z t)) l (nhds (-p3_o f q)) := by
 obtain⟨B,y1,hB,yI,bD⟩:=p3_aV hf q K hK
 have hseg:Tendsto (fun t=>∫ x in (q:ℝ)..(z t).re,f (p3_a x (z t).im)) l (nhds 0) :=
  squeeze_zero_norm' (by
   filter_upwards[hp,hi.eventually (isOpen_Iio.mem_nhds yI),hc] with t h1 h2 h3
   exact (norm_integral_le_of_norm_le_const fun x hx=>bD x (z t).im h1 h2.le
    ((p3_aS hx).trans h3)).trans
     ((p3_6 h3 (mul_pos hB h1).le).trans_eq (by ring:_=B*K*(z t).im^2)))
   (by simpa using (hi.pow 2).const_mul (B*K))
 have h0:=hseg.sub ((p3_aD hf q).comp
  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hi hp))
 rw[zero_sub] at h0;refine h0.congr' ?_
 filter_upwards[hp] with t ht
 have hr:=p3_aW hf q (z t).re ht;dsimp only[Function.comp_apply]
 simp only[p3_a,ofReal_ratCast] at hr;unfold p3_u p3_a;linear_combination hr
private theorem p3_W {g1 g2 : Matrix (Fin 2) (Fin 2) ℤ} (h2 : IsSL2Z g2) (al : Option ℚ) :
 p3_f (p3_h g1 g2) al = p3_f g1 (p3_f g2 al) := by
 have dV : ∀ U D:ℚ,(D=0→U≠0) →
  (if g1 1 0*U+g1 1 1*D=0 then none else some ((g1 0 0*U+g1 0 1*D)/(g1 1 0*U+g1 1 1*D))) =
  p3_f g1 (if D=0 then none else some (U/D)):=fun U D hUD=>by
  by_cases hD:D=0
  · simp only[hD,↓reduceIte,mul_zero,add_zero,p3_f,mul_eq_zero,or_iff_left (hUD hD)];by_cases h1:g1
     1 0=0 <;> simp[h1,mul_div_mul_right _ _ (hUD hD)]
  · simp only[hD,↓reduceIte,p3_f,show (g1 1 0:ℚ)*(U/D)+g1 1 1=(g1 1 0*U+g1 1 1*D)/D by field_simp]
    by_cases hm:(g1 1 0:ℚ)*U+g1 1 1*D=0 <;>
     [simp[hm];(simp[div_ne_zero hm hD,hm];field_simp)]
 have hdet:(g2 0 0:ℚ)*g2 1 1-g2 0 1*g2 1 0=1:=by exact_mod_cast h2
 cases al with
 | none =>
  rw[show p3_f g2 none=if (g2 1 0:ℚ)=0 then none else some ((g2 0 0:ℚ)/g2 1 0) by
   simp[p3_f],←dV (g2 0 0) (g2 1 0) fun a b=>by rw [a, b] at hdet; simp at hdet]
  simp only[p3_f,p3_h,mat2,Fin.isValue,one_ne_zero,↓reduceIte]
  by_cases m:g1 1 0*g2 0 0+g1 1 1*g2 1 0=0
  · rw[if_pos m,if_pos (by exact_mod_cast m)]
  · rw[if_neg m,if_neg (by exact_mod_cast m)];push_cast;rfl
 | some r =>
  change _=p3_f g1 (if (g2 1 0:ℚ)*r+g2 1 1=0 then none else _)
  rw[←dV (g2 0 0*r+g2 0 1) (g2 1 0*r+g2 1 1) fun hD hU=>(one_ne_zero' ℚ)
   (by linear_combination -hdet+(g2 0 0:ℚ)*hD-g2 1 0*hU)]
  simp only[p3_f,p3_h,mat2,Fin.isValue,one_ne_zero,↓reduceIte,Int.cast_add,
   Int.cast_mul];congr 1 <;> [congr 1;congr 1] <;> ring
open Complex MeasureTheory Filter Set in
private theorem p3_bi {N ch f g} (hf : p3_v N ch f) (hg : IsSL2Z g) (x : ℝ) :
 Tendsto (fun R => p3_u f (moebiusAct g (p3_a x R))) atTop (nhds (-p3_j f (p3_f g none))) := by
 let a:=g 0 0;let b:=g 0 1;let c:=g 1 0;let d:=g 1 1;have hdet:a*d-b*c=1:=hg;let A:ℝ:=c*x+d
 have cD : ∀ y,(c:ℂ)*p3_a x y+d=p3_a A (c*y):=fun y=>by
  simp only[A,p3_a];push_cast;ring1
 have zI : ∀ y,(moebiusAct g (p3_a x y)).im=y/(A^2+c^2*y^2):=fun y=>by
  rw[p3_aT hg];change (p3_a x y).im/normSq ((c:ℂ)*p3_a x y+d)=_
  rw[cD,p3_a,p3_a,normSq_add_mul_I];simp only[ add_im,ofReal_im,mul_im,I_re,I_im,ofReal_re,mul_zero,
    mul_one,add_zero,zero_add];congr 1;ring1
 by_cases hc0:c=0
 · rw[show p3_f g none=none from if_pos hc0,p3_j,neg_zero]
   have:d^2=1:=by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (by rw[hc0] at hdet;linarith:a*d=1)
     with ⟨_,e⟩ | ⟨_,e⟩ <;> simp[e]
   exact p3_bK hf (tendsto_id.congr' (by
    filter_upwards[eventually_gt_atTop (0:ℝ)] with R _
    simp[zI R,A,hc0,show (d:ℝ)^2=1 by exact_mod_cast this]))
 · have cR:(c:ℝ)≠0:=Int.cast_ne_zero.mpr hc0;let q:ℚ:=a/c
   have nP : ∀ R > 0,0<A^2+c^2*R^2:=fun R hR =>
    add_pos_of_nonneg_of_pos (sq_nonneg A) (mul_pos (sq_pos_of_ne_zero cR) (sq_pos_of_pos hR))
   rw[show p3_f g none=some q by simp[p3_f,show g 1 0≠0 from hc0,a,c,q],p3_j]
   refine p3_bL hf q (|A| / |(c:ℝ)|) (by simp[div_nonneg])
    (by filter_upwards[eventually_gt_atTop 0] with R hR;exact (zI R).symm▸div_pos hR (nP R hR))
    (squeeze_zero_norm' (by
     filter_upwards[eventually_gt_atTop 0] with R hR
     change |((moebiusAct g (p3_a x R)).im)|≤((c:ℝ)^2)⁻¹ * R⁻¹
     rw[zI,abs_of_pos (div_pos hR (nP R hR))]
     exact (div_le_div_of_nonneg_left hR.le (mul_pos (sq_pos_of_ne_zero cR) (sq_pos_of_pos hR))
      (by linarith [sq_nonneg A])).trans_eq (by field_simp))
     (by simpa using tendsto_inv_atTop_zero.const_mul ((c:ℝ)^2)⁻¹)) ?_
   filter_upwards[eventually_ge_atTop (1:ℝ)] with R hR
   have rP:0<R:=one_pos.trans_le hR
   have nE:(c:ℂ)*p3_a x R+d≠0:=fun h0=>(nP R rP).ne' (by
    have:=congr_arg normSq h0;rw[cD,p3_a,normSq_add_mul_I,map_zero] at this;linarith)
   have rE:(moebiusAct g (p3_a x R)).re-q = -A/(A^2+c^2*R^2)/c:=by
    have hdC:(a:ℂ)*d-b*c=1:=by exact_mod_cast hdet
    rw[show (moebiusAct g (p3_a x R)).re-(q:ℝ)=(moebiusAct g (p3_a x R)-(a/c:ℂ)).re
     by simp[q],show moebiusAct g (p3_a x R)-(a/c:ℂ) = -((p3_a A (c*R))⁻¹)/c by
      rw[←cD];change ((a:ℂ)*p3_a x R+b)/(c*p3_a x R+d)-_=_
      rw[div_sub_div _ _ nE (by exact_mod_cast hc0),←one_div,neg_div,div_div,
       mul_comm _ (c:ℂ),←neg_div];congr 1;linear_combination -hdC,
     ←ofReal_intCast c,div_ofReal_re,neg_re,inv_re,show normSq (p3_a A (c*R))=A^2+c^2*R^2 by
      rw[p3_a,normSq_add_mul_I];ring1];simp[p3_a];ring1
   rw[rE,zI,abs_div,abs_div,abs_neg,abs_of_pos (nP R rP),div_div,mul_comm (A^2+_),div_mul_div_comm]
   exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg A) hR)
    (mul_nonneg (abs_nonneg _) (nP R rP).le)
open Complex MeasureTheory Filter Set intervalIntegral in
private theorem p3_aX {N ch f} (hf : p3_v N ch f) {g} (hg : IsSL2Z g)
 {V : ℂ} (hk : ∀ z ∈ p3_am, slashTwo f g z = V * f z) (al : Option ℚ) :
 p3_j f (p3_f g al) - p3_j f (p3_f g none) = V * p3_j f al := by
 cases al with
 | none=>simp[p3_j]
 | some r =>
  have hdC:(g 0 0:ℂ)*g 1 1-g 0 1*g 1 0=1:=by exact_mod_cast hg
  let E:ℝ→ℂ:=fun y=>r+y*I;let z:ℝ→ℂ:=fun y=>moebiusAct g (E y)
  have gE : ∀ y,E y=p3_a r y:=fun y=>by simp[E,p3_a]
  have nE : ∀ y > 0,(g 1 0:ℂ)*E y+g 1 1≠0:=fun y hy h0=>by
   have h1:g 1 0=0:=by simpa[hy.ne'] using (by simpa[gE,p3_a] using congr_arg im h0:(g 1 0:ℝ)*y=0)
   have h2:g 1 1=0:=by simpa[h1] using h0
   have:g 0 0*g 1 1-g 0 1*g 1 0=1:=hg;rw[h1,h2] at this;norm_num at this
  have hbot:Tendsto (fun e=>p3_u f (z e)) (nhdsWithin 0 (Ioi 0))
   (nhds (-p3_j f (p3_f g (some r)))):=by
   let u:=r.num;let v:ℤ:=r.den;let b:=Int.gcdA u v;let a:=-Int.gcdB u v
   have vP:(0:ℝ)<v:=Nat.cast_pos.mpr r.pos;have sD:=p3_bh r
   let S:=mat2 u a v b;have hS:IsSL2Z S:=by simpa[IsSL2Z,S,mat2,u,v,a,b] using sD
   rw[show p3_f g (some r)=p3_f (p3_h g S) none by
    rw[p3_W hS];dsimp only[S,u,v];simp[p3_f,mat2,Rat.num_div_den r]]
   refine ((p3_bi hf (p3_8 hg hS) (-(b:ℝ)/v)).comp
    (Tendsto.const_mul_atTop (inv_pos.mpr (sq_pos_of_pos vP)) tendsto_inv_nhdsGT_zero)).congr' ?_
   filter_upwards[self_mem_nhdsWithin] with e (he:0<e)
   dsimp only[Function.comp_apply,z];congr 1;let w:=p3_a (-(b:ℝ)/v) (((v:ℝ)^2)⁻¹ * e⁻¹)
   have hv0:(r.den:ℂ)≠0:=Nat.cast_ne_zero.mpr r.pos.ne';have he0:=ofReal_ne_zero.mpr he.ne'
   have wD:(S 1 0:ℂ)*w+S 1 1=((v:ℂ)*e)⁻¹ * I:=by
    simp only[S,mat2,Fin.isValue,one_ne_zero,↓reduceIte,w,p3_a,v];push_cast;field_simp;ring1
   have wN:(S 1 0:ℂ)*w+S 1 1≠0 :=wD▸mul_ne_zero (inv_ne_zero (mul_ne_zero hv0 he0)) I_ne_zero
   rw[show E e=moebiusAct S w by
    have sC:(u:ℂ)*b-a*v=1:=by exact_mod_cast sD
    symm;unfold moebiusAct;dsimp only[E]
    rw[wD,div_eq_iff (wD▸wN),show (r:ℂ)=u/v by
     exact_mod_cast (Rat.num_div_den r).symm]
    simp only[S,mat2,Fin.isValue,one_ne_zero,↓reduceIte,w,p3_a,v]
    push_cast;field_simp;dsimp only[v] at sC
    linear_combination -e*r.den*sC-e*r.den*I_sq]
   have hm : ∀ i,(g i 0:ℂ)*moebiusAct S w+g i 1 =
    ((g i 0*S 0 0+g i 1*S 1 0)*w+(g i 0*S 0 1+g i 1*S 1 1)) /
     (S 1 0*w+S 1 1):=fun i=>by
    rw[eq_div_iff wN];unfold moebiusAct;rw[add_mul,mul_div_assoc',div_mul_cancel₀ _ wN];ring1
   change ((p3_h g S 0 0:ℂ)*w+p3_h g S 0 1)/_=(g 0 0*_+g 0 1)/_
   rw[hm 0,hm 1,div_div_div_cancel_right₀ wN];dsimp only[w];simp[p3_h,mat2]
  have hF : ∀ e R,0<e → e<R →
   V*(∫ y in e..R,I*f (E y))=p3_u f (z R)-p3_u f (z e):=fun e R he hR=>by
   rw[←intervalIntegral.integral_const_mul]
   refine integral_eq_sub_of_hasDerivAt (f:=fun y=>p3_u f (z y)) (fun y hy=>?_)
    (continuousOn_const.mul (by
     rw[uIcc_of_le hR.le];simpa[E,p3_a] using (p3_an hf r).mono
      fun _ (hy:_∈Icc e R)=>he.trans_le hy.1)).intervalIntegrable
   have yP:0<y:=he.trans_le (uIcc_of_le hR.le▸hy).1
   have gY:HasDerivAt E I y:=by
    simpa[E] using ((ofRealCLM.hasDerivAt (x:=y)).mul_const I).const_add (r:ℂ)
   have hs:((g 1 0:ℂ)*E y+g 1 1)^(-2:ℤ)*f (z y)=V*f (E y) :=hk _ (by simpa[E,p3_a] using p3_aR r yP)
   refine ((p3_bJ hf (show 0<(z y).im by
    rw[p3_aT hg,gE];exact div_pos (by simp[p3_a,yP])
     (normSq_pos.mpr (gE y▸nE y yP)))).comp y
    (((gY.const_mul (g 0 0:ℂ)).add_const (g 0 1:ℂ)).div ((gY.const_mul (g 1 0:ℂ)).add_const (g 1
      1:ℂ))
     (nE y yP))).congr_deriv ?_
   rw[show (g 0 0:ℂ)*I*(g 1 0*E y+g 1 1)-(g 0 0*E y+g 0 1)*(g 1 0*I)=I
    by linear_combination I*hdC]
   rw[zpow_neg,zpow_two,inv_eq_one_div] at hs;rw[div_eq_mul_inv,←one_div];linear_combination I*hs
  have hT:Tendsto (fun R=>p3_u f (z R)) atTop (nhds (-p3_j f (p3_f g none))):=by
   simpa[z,gE] using p3_bi hf hg r
  have eQ:=tendsto_nhds_unique ((p3_aD hf r).const_mul V)
   ((tendsto_const_nhds.sub hbot).congr' (by
    filter_upwards[self_mem_nhdsWithin] with e (he:0<e)
    exact (tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Ioi e
     ((p3_M hf r).mono_set (Ioi_subset_Ioi he.le)) tendsto_id).const_mul V)
     ((hT.sub_const _).congr' (by
      filter_upwards[eventually_gt_atTop e] with R hR;exact (hF e R he hR).symm))).symm))
  change p3_j f (p3_f g (some r))-p3_j f (p3_f g none)=V*p3_o f r;linear_combination -eQ
private theorem p3_aY {N ch f} (hf : p3_v N ch f) {g} (hg : IsSL2Z g)
 {V : ℂ} (hk : ∀ z ∈ p3_am, slashTwo f g z = V * f z) (a1 a2 : Option ℚ) :
 p3_j f (p3_f g a1) - p3_j f (p3_f g a2) = V * (p3_j f a1 - p3_j f a2) := by
 linear_combination p3_aX hf hg hk a1-p3_aX hf hg hk a2
private theorem p3_aZ {N ch f} (hf : p3_v N ch f) (r : ℚ) (m : ℤ) :
 normalizedPeriod f (r + m) = normalizedPeriod f r := by
 have hg:InGamma0 N (mat2 1 m 0 1):=⟨by simp[IsSL2Z,mat2],by simp[mat2]⟩
 rw[p3_9 hf,p3_9 hf,show p3_o f (r+m)=p3_o f r by
  simpa[p3_f,p3_j,mat2,hf.1.2.1] using
   p3_aX hf hg.1 (hf.2.2.1 _ hg) (some r)]
private theorem p3_S {N ch f} (hf : p3_v N ch f) (m : ℤ) : normalizedPeriod f m = 0 := by
 simpa[p3_9 hf] using p3_aZ hf 0 m

/-- Unconditional Lebesgue integrability, horizontal contour-limit equivalence
`lim_{eps -> 0^+} int_0^r f(p^k * (x + i * eps)) dx = oldformCuspPeriod f p k r`, and `p^k`-scaling
to `normalizedPeriod f (r * p^k)` for every weight-`2` cusp form `f`. -/
theorem oldformCuspPeriod_integrable_and_horizontal_limit
    {N : ℕ} {chi : ℤ → ℂ} {f : ℂ → ℂ} (hf : IsWeightTwoCuspForm N chi f)
    (p : ℕ) (hp : 0 < p) (k : ℤ) (r : ℚ) :
    MeasureTheory.IntegrableOn
      (fun y : ℝ =>
        Complex.I *
          (f ((((p : ℝ) ^ k * y : ℝ) : ℂ) * Complex.I) -
            f ((((p : ℝ) ^ k : ℝ) : ℂ) * ((r : ℂ) + (y : ℂ) * Complex.I))))
      (Set.Ioi (0 : ℝ)) ∧
    Filter.Tendsto
      (fun eps : ℝ =>
        ∫ x in (0 : ℝ)..(r : ℝ),
          f ((((p : ℝ) ^ k : ℝ) : ℂ) * ((x : ℂ) + (eps : ℂ) * Complex.I)))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (oldformCuspPeriod f p k r)) ∧
    2 * (Real.pi : ℂ) * Complex.I * ((((p : ℝ) ^ k : ℝ) : ℂ) * oldformCuspPeriod f p k r) =
      normalizedPeriod f (r * (p : ℚ) ^ k) := by
  let a:ℝ:=(p:ℝ)^k;have aP:0<a:=zpow_pos (Nat.cast_pos.mpr hp) k
  have aN:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr aP.ne';let rq:ℚ:=r*(p:ℚ)^k
  have rQ:(rq:ℂ)=a*r:=by
   simpa using congr_arg (Complex.ofReal:ℝ→ℂ) (by dsimp[rq,a];push_cast;ring:(rq:ℝ)=a*r)
  let G:ℝ→ℂ:=fun u=>Complex.I*f (((0:ℚ):ℂ)+u*Complex.I) -Complex.I*f ((rq:ℂ)+u*Complex.I)
  have hGe:(fun y:ℝ=>Complex.I*(f (((p:ℝ)^k*y:ℝ)*Complex.I) -
   f (((p:ℝ)^k:ℝ)*(r+y*Complex.I))))=fun y=>G (a*y):=by
   ext y;dsimp only[G,a];rw[rQ,mul_sub];congr 2 <;> [simp;(dsimp only[a];push_cast;congr 1;ring1)]
  have hsc:(a:ℂ)*oldformCuspPeriod f p k r=p3_o f 0-p3_o f rq:=by
   unfold oldformCuspPeriod;rw[hGe,MeasureTheory.integral_comp_mul_left_Ioi G 0 aP,mul_zero,
    Complex.real_smul,Complex.ofReal_inv,←mul_assoc,mul_inv_cancel₀ aN,one_mul,
    MeasureTheory.integral_sub (p3_M hf 0) (p3_M hf rq)];rfl
  refine⟨by
   rw[hGe,MeasureTheory.integrableOn_Ioi_comp_mul_left_iff G 0 aP,mul_zero]
   exact (p3_M hf 0).sub (p3_M hf rq),?_,by rw[hsc,p3_9 hf]⟩
  have aL:Filter.Tendsto (a * ·) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
   tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_const_mul a).tendsto 0).mono_left nhdsWithin_le_nhds)
    (by filter_upwards[self_mem_nhdsWithin] with e (he:0<e);exact mul_pos aP he)
  have hc:=(((p3_aD hf 0).comp aL).sub ((p3_aD hf rq).comp aL)).const_mul ((a⁻¹ : ℝ):ℂ)
  rw[show ((a⁻¹ : ℝ):ℂ)*(p3_o f 0-p3_o f rq)=oldformCuspPeriod f p k r by
   rw[Complex.ofReal_inv,←hsc,←mul_assoc,inv_mul_cancel₀ aN,one_mul]] at hc
  refine hc.congr' ?_;filter_upwards[self_mem_nhdsWithin] with e (he:0<e)
  let H:ℝ→ℂ:=fun u=>f (p3_a u (a*e))
  rw[intervalIntegral.integral_congr (g:=fun x=>H (a*x)) (fun x _=>by
   dsimp[H,p3_a,a];congr 1;push_cast;ring1),
   intervalIntegral.integral_comp_mul_left (f:=H) aP.ne',mul_zero,Complex.real_smul,
   show a*r=(rq:ℝ) by dsimp[rq,a];push_cast;ring1]
  congr 1;simpa[H,p3_a] using (p3_aW hf 0 rq (mul_pos aP he)).symm

open Complex in
private theorem p3_bj {N ch f p} (hf : IsWeightTwoCuspForm N ch f) (hp : 0 < p) (k r) :
  oldformCuspPeriod f p k r = 0 ↔ normalizedPeriod f (r * (p : ℚ) ^ k) = 0 := by
 rw[←(oldformCuspPeriod_integrable_and_horizontal_limit hf p hp k r).2.2,←mul_assoc]
 exact (mul_eq_zero.trans (or_iff_right (mul_ne_zero (mul_ne_zero
  (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  (ofReal_ne_zero.mpr (zpow_pos (Nat.cast_pos.mpr hp) k).ne')))).symm

/-- Universal positive vanishing law: for any weight-`2` cusp form `f in S_2(Gamma_0(N), chi)`
(`N >= 2`), any prime `p`, and any `gamma = [[a, b], [c, d]] in Gamma_1(N)`, if `b = p^e * b_0`
with `p^j * b_0 = 1 (mod d)` for some `j : N`, then `int_0^{gamma 0} f(p^(j - e) * tau) dtau = 0`.
In particular, vanishing holds automatically whenever `p` is a primitive root modulo `|d|`. -/
theorem oldformCuspPeriod_vanishes_of_power_congruent_one
    {N : ℕ} {chi : ℤ → ℂ} {f : ℂ → ℂ} (hN : 2 ≤ N) (hf : IsWeightTwoCuspForm N chi f)
    (p : ℕ) (hp : Nat.Prime p) (gamma : Matrix (Fin 2) (Fin 2) ℤ) (hg : InGamma1 N gamma)
    (e j : ℕ) (b0 : ℤ) (hb : gamma 0 1 = (p : ℤ) ^ e * b0)
    (hcong : gamma 1 1 ∣ ((p : ℤ) ^ j * b0 - 1)) :
    oldformCuspPeriod f p ((j : ℤ) - (e : ℤ)) (cuspRational gamma) = 0 := by
  have _:=hN;rw[p3_bj hf hp.pos];by_cases hd:gamma 1 1=0
  · simp only[cuspRational,hd,Int.cast_zero,div_zero,zero_mul];simpa using p3_S hf 0
  · obtain⟨q,hq⟩:=hcong;have:(p:ℚ)^e≠0:=pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
    have:(gamma 1 1:ℚ)≠0:=Int.cast_ne_zero.mpr hd
    have hn:(p:ℚ)^j*b0=1+gamma 1 1*q:=by exact_mod_cast (by linarith:(p:ℤ)^j*b0=1+gamma 1 1*q)
    rw[show cuspRational gamma*(p:ℚ)^((j:ℤ)-e)=1/(gamma 1 1:ℚ)+q by
     unfold cuspRational;rw[hb,zpow_sub₀ (Nat.cast_ne_zero.mpr hp.ne_zero),zpow_natCast,
      zpow_natCast];push_cast;field_simp;linarith,p3_aZ hf]
    have h0:InGamma0 N (mat2 1 0 (gamma 1 1-1) 1) :=
     ⟨by simp[IsSL2Z,mat2],by simpa[mat2] using hg.2.2⟩
    have hs:=p3_aY hf h0.1 (hf.2.2.1 _ h0) (some 0) (some 1)
    simp only[p3_f,mat2,Fin.isValue,↓reduceIte,one_ne_zero,Int.cast_zero,mul_zero,
     zero_add,add_zero,zero_div,Int.cast_one,mul_one,Int.cast_sub,sub_add_cancel,
     Int.cast_eq_zero,hd,hf.1.2.1,one_mul,p3_j] at hs
    have h1:=p3_S hf 1;rw[p3_9 hf] at h1 ⊢;rw[hs];simpa using h1

private theorem p3_A : p3_v 189 eps7 p3_e := heckeTheta7_newform.1.1
private theorem p3_X : Nat.Prime 7 :=
 split_prime_seven_factors.1.1
private def p3_l : ℕ → ℕ → ℕ → ℕ → ℕ
 | 0,_,m,_=>1%m
 | f+1,b,m,n=>match n with
  | 0=>1%m
  | _=>let h:=p3_l f (b*b%m) m (n/2);match n%2 with | 0=>h | _=>b*h%m
private theorem p3_a0 (f b m n : ℕ) (hn : n < 2 ^ f) : p3_l f b m n = b ^ n % m := by
 induction f generalizing b n with
 | zero=>simp[show n=0 by simpa using hn,p3_l]
 | succ f ih=>cases n with
  | zero=>simp[p3_l]
  | succ k =>
   change (match (k+1)%2 with | 0=>_ | _=>_)=_
   rw[ih _ _ (by rw[pow_succ'] at hn;omega),←Nat.pow_mod,←sq,←pow_mul]
   rcases Nat.mod_two_eq_zero_or_one (k+1) with e | e <;> simp only[e]
   · rw[show 2*((k+1)/2)=k+1 by omega]
   · rw[Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,pow_succ',show 2*((k+1)/2)=k by omega]
private theorem p3_Y (b m n : ℕ) (hn : n < 2048) : ((p3_l 11 b m n : ℕ) : ℤ) = (b : ℤ) ^ n % m := by
 rw[p3_a0 11 b m n hn];exact_mod_cast Int.natCast_emod (b^n) m
open Complex in
private theorem p3_aE : omegaComplex ^ 2 = -1 - omegaComplex := by
 have h3:(Real.sqrt 3:ℂ)^2=3:=by rw[←ofReal_pow,Real.sq_sqrt three_pos.le];norm_num
 unfold omegaComplex;linear_combination (I_sq*(Real.sqrt 3:ℂ)^2-h3)/4
private theorem p3_bM : omegaComplex ^ 3 = 1 := by linear_combination (omegaComplex-1)*p3_aE
private theorem p3_aa (x y : ℤ × ℤ) : p3_b (p3_J x y) = p3_b x + p3_b y := by
 simp only[p3_b,eisensteinToComplex,p3_J,eisensteinAdd,Int.cast_add];ring1
private theorem p3_Z (x y : ℤ × ℤ) : p3_b (p3_i x y) = p3_b x * p3_b y := by
 simp only[p3_b,eisensteinToComplex,p3_i,eisensteinMul,Int.cast_sub,Int.cast_add,Int.cast_mul]
 linear_combination -(x.2:ℂ)*y.2*p3_aE
private theorem p3_ap {x} (h : p3_b x = 0) : x = (0, 0) := by
 have hi:(x.2:ℝ)*(Real.sqrt 3/2)=0:=by
  simpa[p3_b,eisensteinToComplex,omegaComplex,div_eq_mul_inv] using congr_arg Complex.im h
 have h2:x.2=0:=Int.cast_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right
  (div_ne_zero (Real.sqrt_ne_zero'.mpr three_pos) two_ne_zero))
 simp only[p3_b,eisensteinToComplex,h2,Int.cast_zero,zero_mul,add_zero] at h
 exact Prod.ext (Int.cast_eq_zero.mp h) h2
private theorem p3_aF {a b c d : ℤ} (h : a * d - b * c = 1) : Int.gcd c d = 1 :=
 Nat.dvd_one.mp (by
  exact_mod_cast h▸dvd_sub
   (p3_H (Int.gcd_dvd_right c d) a) (p3_H (Int.gcd_dvd_left c d) b))
private theorem p3_aq {x y : ℤ} (h : ∀ p : ℕ, p = 3 ∨ p = 7 → (p : ℤ) ∣ x → (p : ℤ) ∣ y → False) :
 Int.gcd (Int.gcd x y) 189 = 1 := by
 by_contra hn;have hp:=Nat.minFac_prime hn
 have hd:=Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd (Int.gcd (Int.gcd x y) 189))
 have hx:=hd.trans (Int.gcd_dvd_left _ _)
 exact h _ ((hp.dvd_mul.mp (show _∣3^3*7 from
  Int.natCast_dvd_natCast.mp (hd.trans (Int.gcd_dvd_right _ _)))).imp
  (fun a=>(p3_7 hp Nat.prime_three).mp (hp.dvd_of_dvd_pow a))
  ((p3_7 hp p3_X).mp ·))
  (hx.trans (Int.gcd_dvd_left x y)) (hx.trans (Int.gcd_dvd_right x y))
private theorem p3_N {c d} (h : Int.gcd (Int.gcd c d) 189 = 1) {p : ℕ}
 (hp : p = 3 ∨ p = 7) (hc : (p : ℤ) ∣ c) (hd : (p : ℤ) ∣ d) : False := by
 have hg:(p:ℤ)∣(Int.gcd (Int.gcd c d) 189:ℤ) :=
  Int.dvd_coe_gcd (Int.dvd_coe_gcd hc hd) (by rcases hp with rfl | rfl <;> omega)
 rw[h] at hg;rcases hp with rfl | rfl <;> norm_num at hg
open Int in
private theorem p3_bk {u : ℤ} : Int.gcd u 189 = 1 ↔ u % 3 ≠ 0 ∧ u % 7 ≠ 0 := by
 have hs:Int.gcd (Int.gcd u u) 189=Int.gcd u 189:=by
  simp only[Int.gcd,Int.natAbs_natCast,Nat.gcd_self]
 exact⟨fun h=>⟨fun a=>p3_N (hs.trans h) (Or.inl rfl) (dvd_of_emod_eq_zero a)
  (dvd_of_emod_eq_zero a),fun a=>p3_N (hs.trans h) (Or.inr rfl)
  (dvd_of_emod_eq_zero a) (dvd_of_emod_eq_zero a)⟩,fun ⟨a,b⟩=>hs▸p3_aq fun p hp hu _ =>
   by
    rcases hp with rfl | rfl <;> [exact a (emod_eq_zero_of_dvd hu);exact b (emod_eq_zero_of_dvd
     hu)]⟩
open Complex in
private noncomputable def p3_r (a1 a2 : Option ℚ) : ℂ :=
 2*Real.pi*I*(p3_j p3_e a1-p3_j p3_e a2)
private noncomputable def p3_x (g : Matrix (Fin 2) (Fin 2) ℤ) : ℂ :=
 p3_r (p3_f g (some 0)) (p3_f g none)
private theorem p3_bl {g} (hg : IsSL2Z g) :
 p3_x (p3_h (mat2 1 0 63 1) g) = omegaComplex ^ 2 * p3_x g := by
 unfold p3_x p3_r
 rw[p3_W hg,p3_W hg,p3_aY p3_A (g:=mat2 1 0 63 1)
  (by simp[IsSL2Z,mat2]) heckeTheta7_shift_and_gamma0_63.2];ring1
private def p3_y (c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
 let c1:=if c=0 then 189 else c
 let d1:=d+189*((c1.natAbs.primeFactors.filter fun p:ℕ=>d%(p:ℤ)≠0).prod id:ℕ)
 mat2 (Int.gcdB c1 d1) (-Int.gcdA c1 d1) c1 d1
open Int in
private theorem p3_ab {c d} (h : Int.gcd (Int.gcd c d) 189 = 1) : IsSL2Z (p3_y c d) ∧
  (189 : ℤ) ∣ (p3_y c d 1 0 - c) ∧ (189 : ℤ) ∣ (p3_y c d 1 1 - d) := by
 let c1:=if c=0 then 189 else c;let S:=c1.natAbs.primeFactors.filter fun p:ℕ=>d%(p:ℤ)≠0
 let d1:ℤ:=d+189*(S.prod id:ℕ);have W:c1≠0∧(189:ℤ)∣(c1-c):=by by_cases z:c=0 <;> simp[c1,z]
 have hP:Int.gcd c1 d1=1:=by
  by_contra hn;have pP:=Nat.minFac_prime hn
  have hd:=natCast_dvd_natCast.mpr (Nat.minFac_dvd (Int.gcd c1 d1))
  have pC:=hd.trans (Int.gcd_dvd_left c1 d1);have hpd1:=hd.trans (Int.gcd_dvd_right c1 d1)
  by_cases pD:((Int.gcd c1 d1).minFac:ℤ)∣d
  · have pN:(Int.gcd c1 d1).minFac∣189*S.prod id:=by
     exact_mod_cast (show ((Int.gcd c1 d1).minFac:ℤ)∣189*(S.prod id:ℕ) by
      simpa[d1] using dvd_sub
       hpd1 pD)
    rcases pP.dvd_mul.mp pN with h9 | pS
    · have h37:=(pP.dvd_mul.mp (show _∣3^3*7 from h9)).imp
       (fun a=>(p3_7 pP Nat.prime_three).mp (pP.dvd_of_dvd_pow a))
       ((p3_7 pP p3_X).mp ·)
      exact p3_N h h37 (by
       simpa using dvd_sub pC ((by rcases h37 with e | e <;> simp[e]:_∣(189:ℤ)).trans W.2)) pD
    · obtain⟨q,qS,pQ⟩:=(Prime.dvd_finsetProd_iff pP.prime id).mp pS
      obtain⟨hq1,hq2⟩:=Finset.mem_filter.mp qS
      exact hq2 (emod_eq_zero_of_dvd ((p3_7 pP (Nat.mem_primeFactors.mp hq1).1).mp pQ▸pD))
  · exact pD (by simpa[d1] using dvd_sub hpd1 (p3_H (natCast_dvd_natCast.mpr
     (Finset.dvd_prod_of_mem id (show _∈S from Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pP,natCast_dvd.mp pC,natAbs_ne_zero.mpr W.1⟩,fun hm=>pD (dvd_of_emod_eq_zero hm)⟩))) 189))
 refine⟨?_,by
  simpa[p3_y,mat2,c1] using W.2,⟨(S.prod id:ℕ),by dsimp only[p3_y,c1,S];simp[mat2]⟩⟩
 have aB:(1:ℤ)=c1*gcdA c1 d1+d1*gcdB c1 d1:=by simpa[hP] using gcd_eq_gcd_ab c1 d1
 simpa only[IsSL2Z,p3_y,mat2,Fin.isValue,↓reduceIte,one_ne_zero] using (by
  linarith:gcdB c1 d1*d1 - -gcdA c1 d1*c1=1)
private noncomputable def p3_c (c d : ℤ) : ℂ := p3_x (p3_y c d)
private theorem p3_bN {a b} (h : (189 : ℤ) ∣ (a - b)) : eps7 a = eps7 b := by
 have hs : ∀ (m:ℤ) (n:ℕ),eps7 (m+189*n)=eps7 m:=fun m n=>by
  induction n with
  | zero=>simp
  | succ n ih=>rw[show m+189*((n+1:ℕ):ℤ)=m+189*n+(189:ℕ) by
   push_cast;ring,p3_A.1.2.2.2.1,ih]
 obtain⟨k,hk⟩:=h;obtain⟨n,rfl | rfl⟩:=Int.eq_nat_or_neg k <;>
  [rw[show a=b+189*n by linarith,hs];rw[show b=a+189*n by linarith,hs]]
private theorem p3_ac {g} (hg : IsSL2Z g) {c d u} (hu : Int.gcd u 189 = 1)
 (hc : (189 : ℤ) ∣ (c - u * g 1 0)) (hd : (189 : ℤ) ∣ (d - u * g 1 1)) :
 p3_c c d = eps7 u * p3_x g := by
 have hdet:g 0 0*g 1 1-g 0 1*g 1 0=1:=hg
 obtain⟨hls,lC,lD⟩:=p3_ab (p3_aq (x:=c) (y:=d) fun p hp a b=>by
  have h9:(p:ℤ)∣189:=by rcases hp with rfl | rfl <;> omega
  have hpu:(p:ℤ)∣u:=(show u=g 0 0*(u*g 1 1)-g 0 1*(u*g 1 0) by
   linear_combination -u*hdet) ▸
   dvd_sub (p3_H (by simpa using dvd_sub b (h9.trans hd)) _)
    (p3_H (by simpa using dvd_sub a (h9.trans hc)) _)
  exact p3_N (c:=u) (d:=u) (by simpa only[Int.gcd,Int.natAbs_natCast,Nat.gcd_self] using hu) hp hpu
    hpu)
 let L:=p3_y c d;let E:=p3_h L (mat2 (g 1 1) (-g 0 1) (-g 1 0) (g 0 0))
 have LC:(189:ℤ)∣(L 1 0-u*g 1 0):=by simpa using dvd_add lC hc
 have LD:(189:ℤ)∣(L 1 1-u*g 1 1):=by simpa using dvd_add lD hd
 have g0:InGamma0 189 E:=⟨p3_8 hls (by simp[IsSL2Z,mat2];linarith),by
  rw[show E 1 0=(L 1 0-u*g 1 0)*g 1 1-(L 1 1-u*g 1 1)*g 1 0 by
   simp[E,p3_h,mat2];ring1]
  exact dvd_sub (p3_K LC _) (p3_K LD _)⟩
 change p3_x L=_
 rw[show L=p3_h E g by
  ext i j;fin_cases i <;> fin_cases j <;>
   simp only[Fin.zero_eta,Fin.mk_one,E,p3_h,mat2,Fin.isValue,↓reduceIte,one_ne_zero]
  · linear_combination -L 0 0*hdet
  · linear_combination -L 0 1*hdet
  · linear_combination -L 1 0*hdet
  · linear_combination -L 1 1*hdet]
 unfold p3_x p3_r
 rw[p3_W hg,p3_W hg,p3_aY p3_A g0.1 (p3_A.2.2.1 E g0),p3_bN (b:=u) (by
   rw[show E 1 1-u=(L 1 1-u*g 1 1)*g 0 0-(L 1 0-u*g 1 0)*g 0 1 by
    simp[E,p3_h,mat2];linear_combination u*hdet]
   exact dvd_sub (p3_K LD _) (p3_K LC _))];ring1
private theorem p3_a1 {c1 d1 c2 d2 u} (h2 : Int.gcd (Int.gcd c2 d2) 189 = 1)
 (hu : Int.gcd u 189 = 1) (hc : (189 : ℤ) ∣ (c1 - u * c2)) (hd : (189 : ℤ) ∣ (d1 - u * d2)) :
 p3_c c1 d1 = eps7 u * p3_c c2 d2 := by
 obtain⟨sL,⟨a,ha⟩,⟨b,hb⟩⟩:=p3_ab h2
 exact p3_ac sL hu
  (by
   rw[show c1-u*p3_y c2 d2 1 0=c1-u*c2-189*(u*a) by linear_combination -u*ha]
   exact dvd_sub hc (dvd_mul_right _ _))
  (by
   rw[show d1-u*p3_y c2 d2 1 1=d1-u*d2-189*(u*b) by linear_combination -u*hb]
   exact dvd_sub hd (dvd_mul_right _ _))
private theorem p3_aG {c1 d1 c2 d2} (h2 : Int.gcd (Int.gcd c2 d2) 189 = 1)
 (hc : (189 : ℤ) ∣ (c1 - c2)) (hd : (189 : ℤ) ∣ (d1 - d2)) : p3_c c1 d1 = p3_c c2 d2 := by
 simpa[p3_A.1.2.1] using p3_a1 h2 (u:=1) (by norm_num) (by simpa) (by simpa)
private def p3_d (x3 x7 : ℤ) : ℤ := 28*x3-27*x7
private theorem p3_bm {x} (h27 : (27 : ℤ) ∣ x) (h7 : (7 : ℤ) ∣ x) : (189 : ℤ) ∣ x :=
 (show IsCoprime (27:ℤ) 7 from ⟨-1,4,rfl⟩).mul_dvd h27 h7
private theorem p3_a2 {c3 d3 c7 d7} (h3 : c3 % 3 ≠ 0 ∨ d3 % 3 ≠ 0)
 (h7 : c7 % 7 ≠ 0 ∨ d7 % 7 ≠ 0) : Int.gcd (Int.gcd (p3_d c3 c7) (p3_d d3 d7)) 189 = 1 :=
 p3_aq fun p hp hc hd=>by
  unfold p3_d at hc hd
  rcases hp with rfl | rfl <;> [rcases h3 with _ | _;rcases h7 with _ | _] <;> omega
private theorem p3_bn {c7 d7} (h7 : c7 % 7 ≠ 0 ∨ d7 % 7 ≠ 0) :
 (∀ d3, p3_c (p3_d 1 c7) (p3_d (d3 + 9) d7) = omegaComplex * p3_c (p3_d 1 c7) (p3_d d3 d7)) ∧
 (∀ r3, p3_c (p3_d (3 * (r3 + 3)) c7) (p3_d 1 d7) =
  omegaComplex ^ 2 * p3_c (p3_d (3 * r3) c7) (p3_d 1 d7)) := by
 have cm : ∀ {g x3 x7 a} (t s:ℤ),(189:ℤ)∣(g-p3_d x3 x7) →(3:ℤ)∣(a-x3-9*(s+t*x3))/9∧(9:ℤ)∣(a-x3) →
  (189:ℤ)∣(p3_d a x7-p3_d (1+9*t) 1*(63*s+g)) :=
  fun {g x3 x7 a} t s ⟨k,hk⟩ ⟨⟨m,hm⟩,⟨r,hr⟩⟩=>by
   have e:a-x3-9*(s+t*x3)=27*m:=by omega
   unfold p3_d at hk ⊢
   obtain⟨q,hq⟩:(27:ℤ)∣(a-(1+9*t)*(63*s+g)) :=
    ⟨m-(2+21*t)*s-(7*k+x3-x7)*(1+9*t),by linear_combination e-(1+9*t)*hk⟩
   exact p3_bm ⟨28*q+63*s+g-x7,by linear_combination 28*hq⟩
    ⟨4*a-36*t*(63*s+g)-9*s-27*k-4*x3,by linear_combination -hk⟩
 have he : ∀ t,Int.gcd (p3_d (1+9*t) 1) 189=1∧eps7 (p3_d (1+9*t) 1)=1 :=
  fun t=>by
   have hg:Int.gcd (p3_d (1+9*t) 1) 189=1 :=p3_bk.mpr ⟨by unfold p3_d;omega,by unfold p3_d;omega⟩
   exact⟨hg,by
    simp[eps7,hg,eps7Int,show p3_d (1+9*t) 1%7=1 by
     unfold p3_d;omega,eisensteinToComplex]⟩
 have d3 : ∀ {g x y},(189:ℤ)∣(g-p3_d x y)→(3:ℤ)∣(g-x):=fun {_ x y} ⟨k,e⟩ =>
  ⟨63*k+9*(x-y),by unfold p3_d at e;linarith⟩
 refine⟨fun x=>?_,fun r=>?_⟩
 · obtain⟨hs,hc,hd⟩:=p3_ab (p3_a2 (c3:=1) (d3:=x) (by omega) h7)
   set g:=p3_y (p3_d 1 c7) (p3_d x d7);have h1:g 0 0*g 1 1-g 0 1*g 1 0=1:=hs
   obtain⟨u,hu⟩:=d3 hc;obtain⟨v,hv⟩:=d3 hd
   have hn:p3_x (p3_h (mat2 1 0 (-63) 1) g)=omegaComplex*p3_x g:=by
    have z:=p3_bl (p3_8 (a:=mat2 1 0 (-63) 1) (by simp[IsSL2Z,mat2]) hs)
    rw[show p3_h (mat2 1 0 63 1) (p3_h (mat2 1 0 (-63) 1) g)=g by
     ext i j;fin_cases i <;> fin_cases j <;> simp[p3_h,mat2]] at z
    linear_combination -omegaComplex*z-p3_x (p3_h (mat2 1 0 (-63) 1) g)*p3_bM
   rw[p3_ac (p3_8 (a:=mat2 1 0 (-63) 1) (by simp[IsSL2Z,mat2]) hs) (he (g 0 0)).1
    (by simpa[p3_h,mat2] using cm (g 0 0) (-g 0 0) hc ⟨by simp,by simp⟩)
    (by
     simpa[p3_h,mat2] using cm (g 0 0) (-g 0 1) hd ⟨⟨g 0 0*v-g 0 1*u,by
      rw[show x+9-x-9*(-g 0 1+g 0 0*x)=9*(1+g 0 1-g 0 0*x) by
       ring,Int.mul_ediv_cancel_left _ (by omega)]
      linear_combination -h1+g 0 0*hv-g 0 1*hu⟩,⟨1,by ring⟩⟩),(he _).2,one_mul,hn]
   rfl
 · obtain⟨hs,hc,hd⟩:=p3_ab (p3_a2 (c3:=3*r) (d3:=1) (by omega) h7)
   set g:=p3_y (p3_d (3*r) c7) (p3_d 1 d7);have h1:g 0 0*g 1 1-g 0 1*g 1 0=1:=hs
   obtain⟨u,hu⟩:=d3 hc;obtain⟨v,hv⟩:=d3 hd
   rw[p3_ac (p3_8 (a:=mat2 1 0 63 1) (by simp[IsSL2Z,mat2]) hs) (he (-g 0 1)).1
    (by
     simpa[p3_h,mat2] using cm (-g 0 1) (g 0 0) hc ⟨⟨g 0 0*v-g 0 1*u,by
      rw[show 3*(r+3)-3*r-9*(g 0 0 + -g 0 1*(3*r)) =
       9*(1-g 0 0+3*r*g 0 1) by ring,Int.mul_ediv_cancel_left _ (by omega)]
      linear_combination -h1+g 0 0*hv-g 0 1*hu⟩,⟨1,by ring⟩⟩)
    (by simpa[p3_h,mat2] using cm (-g 0 1) (g 0 1) hd ⟨by simp,by simp⟩),
    (he _).2,one_mul,p3_bl hs];rfl
private noncomputable def p3_ad (Q : ℕ) : ℂ :=
 let i3:ℤ:=(Q/8:ℕ);let i7:ℤ:=(Q%8:ℕ)
 p3_c (p3_d (if i3<9 then 1 else 3*(i3-9)) (if i7<7 then 1 else 0))
  (p3_d (if i3<9 then i3 else 1) (if i7<7 then i7 else 1))
private def p3_O (q : ℤ) : ℤ × ℤ :=
 if q%3=0 then (1,0) else if q%3=1 then (0,1) else (-1,-1)
private def p3_t (c d : ℤ) : ℕ × (ℤ × ℤ) :=
 if c%3≠0 then let r:=d*(c^17%27)%27;((r%9).toNat,p3_O (r/9))
 else let r:=c*(d^17%27)%27/3;(9+(r%3).toNat,p3_O (-(r/3)))
private def p3_k (c d : ℤ) : ℕ × (ℤ × ℤ) :=
 if c%7≠0 then ((d*(c^5%7)%7).toNat,eps7Int c) else (7,eps7Int d)
private def p3_I (c d : ℤ) : ℕ × (ℤ × ℤ) :=
 ((p3_t c d).1*8+(p3_k c d).1,p3_i (p3_t c d).2 (p3_k c d).2)
private theorem p3_bo {x : ℤ} {m k : ℕ} [NeZero m] (hc : x.natAbs.Coprime m)
 (he : m.totient = 2 * k) (hk : 1 ≤ k) (y : ℤ) :
 (m : ℤ) ∣ (y - x * (y * (x ^ (2 * k - 1) % m) % m)) := by
 have hu:=congr_arg Units.val ((ZMod.card_units_eq_totient m▸pow_card_eq_one:ZMod.unitOfCoprime
   x.natAbs hc^m.totient=1))
 simp only[he,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Units.val_one,←Nat.cast_pow] at hu
 rw[←Nat.cast_one,ZMod.natCast_eq_natCast_iff] at hu
 obtain⟨q,hq⟩:(m:ℤ)∣(x^(2*k)-1):=by
  rw[pow_mul,←Int.natAbs_sq,←pow_mul,←Int.modEq_iff_dvd];exact_mod_cast hu.symm
 rw[show 2*k=2*k-1+1 by omega,pow_succ'] at hq
 exact⟨x*(y*(x^(2*k-1)%m)/m)+x*y*(x^(2*k-1)/m)-y*q,by
  linear_combination -x*Int.emod_def (y*(x^(2*k-1)%m)) m -x*y*Int.emod_def (x^(2*k-1)) m-y*hq⟩
private theorem p3_bp {x : ℤ} (hx : x % 7 ≠ 0) (y : ℤ) :
 (7 : ℤ) ∣ (y - x * (y * (x ^ 5 % 7) % 7)) :=
 p3_bo (m:=7) (k:=3) (p3_X.coprime_iff_not_dvd.mpr fun h =>
  hx (Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr h))).symm
  (Nat.totient_prime p3_X) (by norm_num) y
private theorem p3_bO {c d} (h : c % 3 ≠ 0 ∨ d % 3 ≠ 0) :
 (p3_t c d).1 < 12 ∧ ∃ v3 c3 d3 : ℤ, v3 % 3 ≠ 0 ∧ (c3 % 3 ≠ 0 ∨ d3 % 3 ≠ 0) ∧
  (27 : ℤ) ∣ (c - v3 * c3) ∧ (27 : ℤ) ∣ (d - v3 * d3) ∧
  ∀ c7 d7, c7 % 7 ≠ 0 ∨ d7 % 7 ≠ 0 → p3_c (p3_d c3 c7) (p3_d d3 d7) = p3_b (p3_t c d).2 *
    p3_c (p3_d (if ((p3_t c d).1 : ℤ) < 9 then 1 else 3 * ((p3_t c d).1 - 9)) c7)
     (p3_d (if ((p3_t c d).1 : ℤ) < 9 then (p3_t c d).1 else 1) d7) := by
 have iv : ∀ {x},x%3≠0→∀ y,(27:ℤ)∣(y-x*(y*(x^17%27)%27)):=fun hx =>
  p3_bo (m:=27) (k:=9) ((Nat.prime_three.coprime_iff_not_dvd.mpr fun z =>
   hx (Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr z))).symm.pow_right 3)
   (by simpa using Nat.totient_prime_pow Nat.prime_three (by omega : 0 < 3)) (by norm_num)
 have pq : ∀ (f:ℤ→ℂ) (x s q:ℤ) (e:ℕ),0≤q → q<3→(e=1∨e=2) →(∀ y,f (y+s)=omegaComplex^e*f y) →
  f (x+s*q)=p3_b (p3_O (if e=1 then q else -q))*f x :=
  fun f x s q e h0 h3 he ht=>by
   rcases (show q=0∨q=1∨q=2 by omega) with rfl | rfl | rfl <;>
    rcases he with rfl | rfl <;>
    simp only[p3_O,p3_b,eisensteinToComplex,Int.reduceNeg,Int.reduceMod,↓reduceIte,
     mul_zero,add_zero,mul_one,
     show x+s*2=x+s+s by ring,ht,pow_one,←mul_assoc,←sq,p3_aE,sub_sq] <;> push_cast <;> ring
 unfold p3_t;by_cases hc3:c%3≠0
 · rw[if_pos hc3];let r:=d*(c^17%27)%27;let i3:=(r%9).toNat;let q:=r/9
   have:0≤r∧r<27:=⟨Int.emod_nonneg _ (by omega:(27:ℤ)≠0),
     Int.emod_lt_of_pos _ (by omega:(0:ℤ)<27)⟩
   refine⟨by change i3<12;omega,c,1,r,hc3,by omega,by simp,iv hc3 d,fun c7 d7 h7=>?_⟩
   have X:(i3:ℤ)<9:=by omega
   dsimp only;rw[if_pos X,if_pos X,show r=(i3:ℤ)+9*q by omega]
   exact pq (fun y=>p3_c (p3_d 1 c7) (p3_d y d7)) i3 9 q 1 (by omega) (by omega)
    (Or.inl rfl) fun y=>by simpa using (p3_bn h7).1 y
 · have hd3:=h.resolve_left hc3;rw[if_neg hc3];let m:=c*(d^17%27)%27
   have:m%3=0:=by
    obtain⟨k,hk⟩:(3:ℤ)∣c:=by omega
    dsimp[m];rw[hk,mul_assoc];omega
   have:0≤m∧m<27:=⟨Int.emod_nonneg _ (by omega:(27:ℤ)≠0),
     Int.emod_lt_of_pos _ (by omega:(0:ℤ)<27)⟩
   let r9:=m/3;let r3:=(r9%3).toNat;let q:=r9/3
   refine⟨by
    change 9+r3<12;omega,d,3*r9,1,hd3,by
     omega,(show 3*r9=m by omega).symm▸iv hd3 c,by simp,fun c7 d7 h7=>?_⟩
   have nL : ¬(((9+r3:ℕ):ℤ)<9):=by omega
   dsimp only;rw[if_neg nL,if_neg nL,show ((9+r3:ℕ):ℤ)-9=r3 by
    omega,show r9=(r3:ℤ)+3*q by omega]
   exact pq (fun y=>p3_c (p3_d (3*y) c7) (p3_d 1 d7)) r3 3 q 2 (by omega) (by omega)
    (Or.inr rfl) (p3_bn h7).2
private theorem p3_bq {c d} (h : c % 7 ≠ 0 ∨ d % 7 ≠ 0) :
 (p3_k c d).1 < 8 ∧ ∃ v7 : ℤ, v7 % 7 ≠ 0 ∧ (p3_k c d).2 = eps7Int v7 ∧
  (7 : ℤ) ∣ (c - v7 * if ((p3_k c d).1 : ℤ) < 7 then 1 else 0) ∧
  (7 : ℤ) ∣ (d - v7 * if ((p3_k c d).1 : ℤ) < 7 then ((p3_k c d).1 : ℤ) else 1) := by
 unfold p3_k;by_cases hc7:c%7≠0
 · rw[if_pos hc7];dsimp only;have h0:=Int.emod_nonneg (d*(c^5%7)) (by omega : (7 : ℤ) ≠ 0)
   have:=Int.emod_lt_of_pos (d*(c^5%7)) (by omega : (0 : ℤ) < 7)
   have X:(((d*(c^5%7)%7).toNat:ℕ):ℤ)<7:=by omega
   exact⟨by
    omega,c,hc7,rfl,by
     rw[if_pos X];simp,by rw[if_pos X,Int.toNat_of_nonneg h0];exact p3_bp hc7 d⟩
 · rw[if_neg hc7];exact⟨by norm_num,d,h.resolve_left hc7,rfl,by simp;omega,by norm_num⟩
private theorem p3_aH {c d} (h : Int.gcd (Int.gcd c d) 189 = 1) :
 p3_c c d = p3_b (p3_I c d).2 * p3_ad (p3_I c d).1 := by
 have nb : ∀ p:ℕ,p=3∨p=7 → c%p≠0∨d%p≠0:=fun p hp=>by
  by_contra n;exact p3_N h hp (by omega) (by omega)
 obtain⟨_,v3,c3,d3,_,hc3,h1,h2,tW⟩:=p3_bO (nb 3 (Or.inl rfl))
 obtain⟨_,v7,_,u7,h3,h4⟩:=p3_bq (nb 7 (Or.inr rfl));let c7:ℤ:=if ((p3_k c d).1:ℤ)<7 then 1 else 0
 let d7:ℤ:=if ((p3_k c d).1:ℤ)<7 then (p3_k c d).1 else 1
 have hc7:c7%7≠0∨d7%7≠0:=by dsimp [c7, d7]; split_ifs <;> omega
 let u:=p3_d v3 v7
 have hu:Int.gcd u 189=1:=p3_bk.mpr ⟨by unfold u p3_d;omega,by unfold u p3_d;omega⟩
 have cD : ∀ x a b,(27:ℤ)∣(x-v3*a)→(7:ℤ)∣(x-v7*b) →
  (189:ℤ)∣(x-u*p3_d a b):=fun x a b ⟨k1,e1⟩ ⟨k2,e2⟩ =>
  p3_bm ⟨k1-u*(a-b)-a*(v3-v7),by dsimp[u,p3_d];linear_combination e1⟩
   ⟨k2-4*u*(a-b)-4*b*(v3-v7),by dsimp[u,p3_d];linear_combination e2⟩
 rw[p3_a1 (p3_a2 hc3 hc7) hu (cD c c3 c7 h1 h3) (cD d d3 d7 h2 h4),show eps7 u=p3_b (p3_k c d).2 by
   change _=(fun z:ℤ×ℤ=>(z.1:ℂ)+z.2*omegaComplex) _;simp[eps7,hu,u7,eps7Int,eisensteinToComplex,show
     u%7=v7%7 by unfold u p3_d;omega],
  tW c7 d7 hc7];unfold p3_I p3_ad
 rw[show ((p3_t c d).1*8+(p3_k c d).1)/8=(p3_t c d).1 by
  omega,show ((p3_t c d).1*8+(p3_k c d).1)%8=(p3_k c d).1 by omega,p3_Z];ring1
private theorem p3_br {c d} (h : Int.gcd (Int.gcd c d) 189 = 1) :
 p3_c c d + p3_c (-d) c = 0 ∧ p3_c c d + p3_c d (-c - d) + p3_c (-c - d) c = 0 := by
 obtain⟨hl,⟨a,ha⟩,⟨b,hb⟩⟩:=p3_ab h
 have er : ∀ {c' d'} (u:ℤ) (m) (hm:IsSL2Z m),(u=1∨u = -1) →(189:ℤ)∣(c'-u*p3_h (p3_y c d) m 1 0) →
  (189:ℤ)∣(d'-u*p3_h (p3_y c d) m 1 1) →
  p3_c c' d'=p3_r (p3_f (p3_y c d) (p3_f m (some 0)))
   (p3_f (p3_y c d) (p3_f m none)):=fun u m hm hu h1 h2=>by
  rw[p3_ac (p3_8 hl hm) (by rcases hu with rfl | rfl <;> norm_num) h1 h2,
   show eps7 u=1 by rcases hu with rfl | rfl <;> simp[eps7,eps7Int,eisensteinToComplex],
   one_mul];unfold p3_x p3_r;rw[p3_W hm,p3_W hm]
 change p3_x _+_=0∧p3_x _+_+_=0
 rw[er (-1) (mat2 0 (-1) 1 0) (by simp[IsSL2Z,mat2]) (Or.inr rfl)
  ⟨b,by simp[p3_h,mat2];linarith⟩ ⟨-a,by simp[p3_h,mat2];linarith⟩,
  er 1 (mat2 0 (-1) 1 (-1)) (by simp[IsSL2Z,mat2]) (Or.inl rfl)
   ⟨-b,by simp[p3_h,mat2];linarith⟩ ⟨a+b,by simp[p3_h,mat2];linarith⟩,
  er 1 (mat2 (-1) 1 (-1) 0) (by simp[IsSL2Z,mat2]) (Or.inl rfl)
   ⟨a+b,by simp[p3_h,mat2];linarith⟩ ⟨-a,by simp[p3_h,mat2];linarith⟩]
 unfold p3_x p3_r;simp only[p3_f,mat2,Fin.isValue,↓reduceIte,one_ne_zero,
  (by norm_num:(-1:ℤ)≠0),(by norm_num:(-1:ℚ)≠0),Int.cast_zero,Int.cast_one,
  Int.cast_neg,Int.cast_eq_zero,mul_zero,mul_one,zero_add,add_zero,div_one,div_neg,
  neg_neg];exact⟨by ring,by ring⟩
open Complex in
private theorem p3_bP {z} (hz : z ∈ p3_am) : 2 * eps7 2 * p3_e (2 * z) +
  (1 / 2 : ℂ) * (p3_e (z / 2) + p3_e ((z + 1) / 2)) = 0 := by
 obtain⟨_,_,h0,_,h2,_,_,mL,rC⟩:=heckeCoeff7_multiplicative
 have hc2 : ∀ m,heckeCoeff7 (2*m)=if m%2=0 then -2*eps7 2*heckeCoeff7 (m/2) else 0 :=
  fun m=>by
   by_cases hm:m%2=0
   · obtain⟨r,rfl⟩ : ∃ r,m=2*r:=⟨m/2,by omega⟩
     simp only[hm,↓reduceIte,Nat.mul_div_cancel_left r two_pos];by_cases hr:r=0
     · simp[hr,h0]
     · let k:=r.factorization 2;let s:=r/2^k;have hrs:2^k*s=r:=Nat.ordProj_mul_ordCompl_eq_self r 2
       have cP:=(Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two hr)).pow_left
       have h1:=mL (2^k) s (cP k);rw[hrs] at h1
       rw[show 2*(2*r)=2^(k+2)*s by
        rw[←hrs];ring,mL _ _ (cP _),rC 2 k Nat.prime_two,h2,h1];push_cast;ring1
   · simp[hm,mL 2 m (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)),h2]
 have fE:=heckeTheta7_newform.1.2.1;have hy:0<z.im:=hz;let q:ℕ→ℂ→ℂ:=fun n w=>exp (2*Real.pi*I*n*w)
 have aD:=(((fE (z/2) (show 0<(z/2).im by simp[hy])).add
  (fE ((z+1)/2) (show 0<((z+1)/2).im by simp[hy]))).mul_left (1/2:ℂ)).congr_fun
  (g:=fun n=>if n%2=0 then heckeCoeff7 n*q (n/2) z else 0) fun n=>by
   change _=(1/2:ℂ)*(heckeCoeff7 n*q n (z/2)+heckeCoeff7 n*q n ((z+1)/2))
   rw[show q n ((z+1)/2)=q n (z/2)*(-1)^n by
    dsimp[q];rw[show 2*(Real.pi:ℂ)*I*n*((z+1)/2) =
     2*Real.pi*I*n*(z/2)+n*(Real.pi*I) by ring,exp_add,exp_nat_mul,exp_pi_mul_I]]
   rcases Nat.even_or_odd' n with ⟨m,rfl | rfl⟩
   · simp only[Nat.mul_mod_right,↓reduceIte,Nat.mul_div_cancel_left m two_pos,pow_mul,
      neg_one_sq,one_pow,show q (2*m) (z/2)=q m z by dsimp[q];congr 1;push_cast;ring1]
     ring
   · simp[pow_add,pow_mul]
 have hi:Function.Injective (2 * · : ℕ→ℕ):=fun _ _ (e:2*_=2*_)=>by omega
 have eV : ∀ {f:ℕ→ℂ} {s},HasSum (fun n=>if n%2=0 then f n else 0) s →
  HasSum (fun m=>f (2*m)) s:=fun hs =>
  ((hi.hasSum_iff fun n hn=>if_neg fun e=>hn ⟨n/2,by dsimp;omega⟩).mpr hs).congr_fun
   fun _=>by simp
 have ha2:=eV aD;simp_rw[Nat.mul_div_cancel_left _ two_pos,hc2] at ha2
 have a4:HasSum (fun r=>-2*eps7 2*(heckeCoeff7 r*q r (2*z))) _ :=
  (eV (f:=fun m=>-2*eps7 2*heckeCoeff7 (m/2)*q m z)
   (by simpa[ite_mul] using ha2)).congr_fun fun r=>by
    simp only[Nat.mul_div_cancel_left r two_pos,show q (2*r) z=q r (2*z) by
     dsimp[q];congr 1;push_cast;ring1];ring1
 have z0:=a4.unique ((fE (2*z) (show 0<(2*z).im by simp[hy])).mul_left (-2*eps7 2))
 change 2⁻¹ * (p3_e _+p3_e _) = -2*eps7 2*p3_e _ at z0;linear_combination z0
private def p3_m (u v : ℤ) : Option ℚ := if v=0 then none else some (u/v)
private theorem p3_D (a b c d : ℤ) (h : a * d - b * c = 1) :
 p3_r (p3_m b d) (p3_m a c) = p3_c c d := by
 have hx:=p3_ac (g:=mat2 a b c d) (c:=c) (d:=d) (by simpa[IsSL2Z,mat2] using h) (u:=1)
  (by norm_num) (by simp[mat2]) (by simp[mat2])
 rw[p3_A.1.2.1,one_mul] at hx;rw[hx];simp[p3_x,p3_f,p3_m,mat2]
open Complex MeasureTheory Set in
private theorem p3_bQ (u1 v1 u2 v2 : ℤ) : eps7 2 * p3_r (p3_m (2 * u1) v1) (p3_m (2 * u2) v2) +
  p3_r (p3_m u1 (2 * v1)) (p3_m u2 (2 * v2)) +
  p3_r (p3_m (u1 + v1) (2 * v1)) (p3_m (u2 + v2) (2 * v2)) = 0 := by
 have hsc : ∀ (a:ℚ) (ha:0<(a:ℝ)) (r:ℚ) (k:ℂ),k*p3_o p3_e (a*r)=(∫ y in Ioi (0:ℝ),
   k*a*(I*p3_e (a*(r+y*I)))) ∧
  IntegrableOn (fun y:ℝ=>k*a*(I*p3_e (a*(r+y*I)))) (Ioi 0) :=
  fun a ha r k=>by
   have fE : ∀ x:ℝ,I*p3_e (((a*r:ℚ):ℂ)+((a:ℝ)*x:ℝ)*I) =
    I*p3_e (a*(r+x*I)):=fun y=>by congr 2;push_cast;ring1
   have hc:=integral_comp_mul_left_Ioi
    (fun u:ℝ=>I*p3_e (((a*r:ℚ):ℂ)+u*I)) 0 ha
   rw[mul_zero,real_smul,ofReal_inv] at hc;simp_rw[fE] at hc
   have hi:IntegrableOn (fun y:ℝ=>I*p3_e (a*(r+y*I))) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff _ 0 ha).mpr
     (mul_zero (a:ℝ)▸p3_M p3_A (a*r))).congr_fun (fun y _=>fE y) p3_L
   refine⟨?_,hi.const_mul _⟩
   rw[integral_const_mul,hc,←mul_assoc,mul_assoc k,ofReal_ratCast,←ofReal_ratCast a,
    mul_inv_cancel₀ (ofReal_ne_zero.mpr ha.ne'),mul_one];rfl
 have cV : ∀ u v,eps7 2*p3_j p3_e (p3_m (2*u) v) +p3_j p3_e (p3_m u (2*v)) +
  p3_j p3_e (p3_m (u+v) (2*v))=0:=fun u v=>by
  by_cases hv:v=0
  · simp[p3_m,hv,p3_j]
  · let r:ℚ:=u/v;have:(v:ℚ)≠0:=Int.cast_ne_zero.mpr hv
    simp only[p3_m,hv,mul_ne_zero (two_ne_zero' ℤ) hv,↓reduceIte,p3_j]
    rw[show ((2*u:ℤ):ℚ)/v=2*r by
     push_cast;ring,show (u:ℚ)/(2*v:ℤ)=1/2*r by push_cast;ring,
      show ((u+v:ℤ):ℚ)/(2*v:ℤ)=1/2*(r+1) by dsimp[r];push_cast;field_simp]
    obtain⟨e1,i1⟩:=hsc 2 two_pos r (eps7 2);obtain⟨e2,i2⟩:=hsc (1/2) (by norm_num) r 1
    obtain⟨e3,i3⟩:=hsc (1/2) (by norm_num) (r+1) 1;simp only[one_mul] at e2 i2 e3 i3
    rw[e1,e2,e3,←integral_add i1 i2]
    refine (integral_add (i1.add i2) i3).symm.trans ((setIntegral_congr_fun p3_L
     fun y (hy:0<y)=>?_).trans (integral_zero _ _))
    dsimp only[Pi.add_apply];have ht:=p3_bP (show 0<((r:ℂ)+y*I).im by simp[hy])
    push_cast;simp only[div_eq_inv_mul,mul_one] at ht ⊢
    rw[show (2:ℂ)⁻¹ * (r+1+y*I)=2⁻¹ * (r+y*I+1) by ring1];linear_combination I*ht
 unfold p3_r;linear_combination 2*(Real.pi:ℂ)*I*(cV u1 v1-cV u2 v2)
private theorem p3_ae {c d x y} (h : Int.gcd (Int.gcd c d) 189 = 1)
 (hx : ∀ p : ℕ, p = 3 ∨ p = 7 → (p : ℤ) ∣ x → (p : ℤ) ∣ y → (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d) :
 Int.gcd (Int.gcd x y) 189 = 1 :=
 p3_aq fun p hp a b=>let ⟨hc,hd⟩:=hx p hp a b;p3_N h hp hc hd
private theorem p3_bs {c d} (h : Int.gcd (Int.gcd c d) 189 = 1) :
 Int.gcd (Int.gcd c (2 * d)) 189 = 1 ∧ Int.gcd (Int.gcd (2 * c) d) 189 = 1 ∧
  Int.gcd (Int.gcd (c + d) (2 * d)) 189 = 1 ∧ Int.gcd (Int.gcd (2 * c) (c + d)) 189 = 1 :=
 ⟨p3_ae h fun _ p a b=>⟨a,by rcases p with rfl | rfl <;> omega⟩,
  p3_ae h fun _ p a b=>⟨by rcases p with rfl | rfl <;> omega,b⟩,p3_ae h fun _ p a b=>⟨by
   rcases p with rfl | rfl <;> omega,by rcases p with rfl | rfl <;> omega⟩,
  p3_ae h fun _ p a b=>⟨by
   rcases p with rfl | rfl <;> omega,by rcases p with rfl | rfl <;> omega⟩⟩
private theorem p3_bR {c d} (h : Int.gcd (Int.gcd c d) 189 = 1) :
 p3_c c (2 * d) + p3_c (2 * c) d + p3_c (c + d) (2 * d) + p3_c (2 * c) (c + d) = 0 := by
 have hs2 : ∀ u v,p3_m (2*u) (2*v)=p3_m u v:=fun u v=>by
  by_cases hv:v=0 <;> simp[p3_m,hv,mul_div_mul_left _ _ (two_ne_zero' ℚ)]
 have hhf : ∀ p q r s:ℤ,p*s-q*r=1 → p3_r (p3_m q (2*s)) (p3_m p (2*r)) =
  if p%2=0 then p3_c r (2*s) else if q%2=0 then p3_c (2*r) s
  else p3_c (2*r) (r+s)+p3_c (r+s) (2*s):=fun p q r s hd=>by
  by_cases hp:p%2=0
  · obtain⟨k,rfl⟩ : ∃ k,p=2*k:=⟨p/2,by omega⟩;simp[hp,hs2,p3_D k q r (2*s) (by linarith)]
  · by_cases hq:q%2=0
    · obtain⟨k,rfl⟩ : ∃ k,q=2*k:=⟨q/2,by omega⟩;simp[hp,hq,hs2,p3_D p k (2*r) s (by linarith)]
    · obtain⟨m,hm⟩ : ∃ m,p+q=2*m:=⟨(p+q)/2,by omega⟩
      simp only[hp,hq,↓reduceIte,←p3_D p m (2*r) (r+s) (by linear_combination hd+r*hm),
       ←p3_D m q (r+s) (2*s) (by linear_combination hd-s*hm),p3_r];ring1
 have he2 : ∀ {u v x y:ℤ},u*y-v*x=1 → eps7 2*p3_c x y=p3_c (2*x) (2*y) :=
  fun h1=>(p3_a1 (by rw[p3_aF h1];norm_num) (by norm_num) (by simp) (by simp)).symm
 obtain⟨sL,⟨kc,kC⟩,⟨kd,kD⟩⟩:=p3_ab h
 set g:=p3_y c d;let a:=g 0 0;let b:=g 0 1;let c1:=g 1 0;let d1:=g 1 1
 have hdet:a*d1-b*c1=1:=sL;have ht:=p3_bQ b d1 a c1
 have hm2:eps7 2*p3_r (p3_m (2*b) d1) (p3_m (2*a) c1) =
  if d1%2=0 then p3_c (2*c1) d1 else if c1%2=0 then p3_c c1 (2*d1)
  else p3_c (2*c1) (c1+d1)+p3_c (c1+d1) (2*d1):=by
  by_cases hs:d1%2=0
  · obtain⟨k,hk⟩ : ∃ k,d1=2*k:=⟨d1/2,by omega⟩;have h1:2*a*k-b*c1=1:=by rw[hk] at hdet;linarith
    rw[if_pos hs,hk,hs2,p3_D _ _ _ _ h1,he2 h1]
  · by_cases hr:c1%2=0
    · obtain⟨k,hk⟩ : ∃ k,c1=2*k:=⟨c1/2,by omega⟩;have h1:a*d1-2*b*k=1:=by rw[hk] at hdet;linarith
      rw[if_neg hs,if_pos hr,hk,hs2,p3_D _ _ _ _ h1,he2 h1]
    · obtain⟨m,hm⟩ : ∃ m,c1+d1=2*m:=⟨(c1+d1)/2,by omega⟩
      have h1:2*a*m-(a+b)*c1=1:=by linear_combination hdet-a*hm
      have h2:(a+b)*d1-2*b*m=1:=by linear_combination hdet+b*hm
      rw[if_neg hs,if_neg hr,show p3_r (p3_m (2*b) d1) (p3_m (2*a) c1)=p3_c c1 m+p3_c m d1 by
        rw[←p3_D _ _ _ _ h1,←p3_D _ _ _ _ h2];unfold p3_r;ring,
       mul_add,he2 h1,he2 h2,←hm]
 rw[hm2,hhf a b c1 d1 hdet,hhf (a+c1) (b+d1) c1 d1 (by linarith)] at ht
 have s1:p3_c c1 (2*d1)+p3_c (2*c1) d1 +
  p3_c (c1+d1) (2*d1)+p3_c (2*c1) (c1+d1)=0:=by
  have hp:(a*d1-b*c1)%2=1:=by rw[hdet];rfl
  rw[Int.sub_emod,Int.mul_emod a,Int.mul_emod b] at hp
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
   rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
   rcases Int.emod_two_eq_zero_or_one c1 with hc | hc <;>
   rcases Int.emod_two_eq_zero_or_one d1 with hd | hd
  all_goals rw[ha,hb,hc,hd] at hp;first | omega |
   (rw[Int.add_emod a,Int.add_emod b] at ht
    simp only[ha,hb,hc,hd,Int.reduceAdd,Int.reduceMod,one_ne_zero,↓reduceIte] at ht
    linear_combination ht)
 have d2 : ∀ {x y k},x-y=189*k→(189:ℤ)∣(2*x-2*y):=fun {x y k} e=>⟨2*k,by linarith⟩
 have ds:(189:ℤ)∣(c1+d1-(c+d)):=⟨kc+kd,by change g 1 0+g 1 1-_=_;linarith⟩;have pr:=p3_bs h
 rwa[p3_aG pr.1 ⟨kc,kC⟩ (d2 kD),p3_aG pr.2.1 (d2 kC) ⟨kd,kD⟩,
  p3_aG pr.2.2.1 ds (d2 kD),p3_aG pr.2.2.2 (d2 kC) ds] at s1
open Complex MeasureTheory Set in
private theorem p3_a3 : (3 : ℂ) * p3_c 0 1 = p3_b (-1, -2) * p3_p := by
 rw[←p3_D 1 0 0 1 (by norm_num)];unfold p3_p cmFundamentalPeriod
 simp only[p3_r,p3_m,p3_j,p3_o,one_ne_zero,↓reduceIte,Int.cast_zero,zero_div,
  Rat.cast_zero,zero_add,sub_zero]
 have h3:p3_b (-1,-2)*p3_b (1,2)=3:=by
  rw[←p3_Z];norm_num[p3_i,eisensteinMul,p3_b,eisensteinToComplex]
 change _=_*(p3_b (1,2)*_ * ∫ y in Ioi (0:ℝ),I*p3_e (y*I))
 linear_combination -h3*(2*Real.pi*I * ∫ y in Ioi (0:ℝ),I*p3_e (y*I))
open Complex MeasureTheory Set in
private theorem p3_bS : 3 * p3_ad 85 = p3_b (3, 0) * p3_p := by
 have hs:p3_c 3 1+p3_b (-1,1)*p3_c 0 1=0:=by
  have hv:p3_o p3_e (1/3)=omegaComplex*p3_o p3_e 0:=by
   unfold p3_o;rw[←integral_const_mul];refine setIntegral_congr_fun p3_L fun y (hy:0<y)=>?_
   rw[show (((1/3:ℚ):ℂ)+y*I)=y*I+1/3 by
    push_cast;ring1,
     show p3_e (y*I+1/3)=omegaComplex*p3_e (y*I) from heckeTheta7_shift_and_gamma0_63.1 _ (show
       0<((y:ℂ)*I).im by simp[hy]),Rat.cast_zero,zero_add];ring1
  rw[←p3_D 1 0 3 1 (by norm_num),←p3_D 1 0 0 1 (by norm_num)]
  simp only[p3_m,OfNat.ofNat_ne_zero,one_ne_zero,↓reduceIte,Int.cast_one,
   Int.cast_ofNat,Int.cast_zero,zero_div,p3_r,p3_j,hv,p3_b,eisensteinToComplex]
  push_cast;ring
 have h:=p3_aH (c:=3) (d:=1) (by norm_num)
 rw[show p3_I 3 1=(85,(-1,-1)) by
  norm_num[p3_I,p3_t,p3_O,p3_k,eps7Int,p3_i,eisensteinMul];rfl] at h
 refine mul_left_cancel₀ (a:=p3_b (-1,-1)) (mt p3_ap (by norm_num)) ?_
 have h1:p3_b (-1,-1)*(3*p3_ad 85) +
  p3_b (-1,1)*(p3_b (-1,-2)*p3_p)=0:=by
  rw[←p3_a3];linear_combination (3:ℂ)*hs-3*h
 dsimp only[p3_b,eisensteinToComplex] at h1 ⊢;push_cast at h1 ⊢;linear_combination h1+2*p3_p*p3_aE
private def p3_af (q : ℤ) : ℤ × ℤ :=
 match (q%3).toNat with | 0=>(1,0) | 1=>(0,1) | _=>(-1,-1)
private def p3_ag (u : ℤ) : ℤ × ℤ :=
 match (u%7).toNat with | 0=>(0,0) | 1 | 6=>(1,0) | 3 | 4=>(-1,-1) | _=>(0,1)
private def p3_E (c d : ℤ) : ℕ × (ℤ × ℤ) :=
 let p3:ℕ×(ℤ×ℤ):=match (c%3).toNat with
  | 0=>let r:=(c%27).toNat*p3_l 11 (d%27).toNat 27 17%27/3
   (9+r%3,p3_af (-((r/3:ℕ):ℤ)))
  | _=>let r:=(d%27).toNat*p3_l 11 (c%27).toNat 27 17%27;(r%9,p3_af (r/9:ℕ))
 let p7:ℕ×(ℤ×ℤ):=match (c%7).toNat with
  | 0=>(7,p3_ag d) | m=>((d%7).toNat*p3_l 11 m 7 5%7,p3_ag c)
 (p3.1*8+p7.1,p3_i p3.2 p7.2)
open Int in
private theorem p3_ar (c d : ℤ) : p3_E c d = p3_I c d := by
 have hu : ∀ q,p3_af q=p3_O q:=fun q=>by
  unfold p3_af p3_O;rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h | h | h <;> simp[h]
 have he : ∀ u,p3_ag u=eps7Int u:=fun u=>by
  unfold p3_ag eps7Int;have:=emod_nonneg u (by omega : (7 : ℤ) ≠ 0)
  have:=emod_lt_of_pos u (by omega : (0 : ℤ) < 7);let r:=(u%7).toNat;have hr:u%7=r:=by omega
  have:r<7:=by omega
  change (match r with | 0=>(0,0) | 1 | 6=>(1,0) | 3 | 4=>(-1,-1) | _=>(0,1))=_
  rw[hr];interval_cases r <;> simp
 have hm : ∀ (a b:ℤ) (m e:ℕ),0<(m:ℤ) → e<2048 →
  (((a%m).toNat*p3_l 11 (b%m).toNat m e%m:ℕ):ℤ)=a*(b^e%m)%m :=
  fun a b m e hm0 hel=>by
   have hp : ∀ n:ℕ,(b%m)^n%m=b^n%m:=fun n=>by
    induction n with
    | zero=>simp
    | succ n ih=>rw[pow_succ,pow_succ,mul_emod,ih,emod_emod,←mul_emod]
   rw[natCast_emod,Nat.cast_mul,p3_Y _ m e hel,toNat_of_nonneg (emod_nonneg a hm0.ne'),
    toNat_of_nonneg (emod_nonneg b hm0.ne'),hp,mul_emod,emod_emod,←mul_emod]
 have h3:(match (c%3).toNat with
  | 0=>let r:=(c%27).toNat*p3_l 11 (d%27).toNat 27 17%27/3
   (9+r%3,p3_af (-((r/3:ℕ):ℤ)))
  | _=>let r:=(d%27).toNat*p3_l 11 (c%27).toNat 27 17%27
   (r%9,p3_af (r/9:ℕ)))=p3_t c d:=by
  unfold p3_t;by_cases h:c%3=0
  · have e:=hm c d 27 17 (by norm_num) (by norm_num);norm_num only[Nat.cast_ofNat] at e
    simp only[h,toNat_zero,ne_eq,not_true_eq_false,↓reduceIte,←e,←hu]
    generalize (c%27).toNat*p3_l 11 (d%27).toNat 27 17%27=n;congr 2
  · obtain⟨k,hk⟩ : ∃ k,(c%3).toNat=k+1 :=
     ⟨(c%3).toNat-1,by have:=emod_nonneg c (by omega);omega⟩
    have e:=hm d c 27 17 (by norm_num) (by norm_num);norm_num only[Nat.cast_ofNat] at e
    simp only[hk,h,ne_eq,not_false_eq_true,↓reduceIte,←e,←hu]
    generalize (d%27).toNat*p3_l 11 (c%27).toNat 27 17%27=n;congr 2
 have h7:(match (c%7).toNat with
  | 0=>(7,p3_ag d)
  | m=>((d%7).toNat*p3_l 11 m 7 5%7,p3_ag c))=p3_k c d:=by
  unfold p3_k;by_cases h:c%7=0
  · simp[h,he]
  · obtain⟨k,hk⟩ : ∃ k,(c%7).toNat=k+1 :=
     ⟨(c%7).toNat-1,by have:=emod_nonneg c (by omega);omega⟩
    have e:=hm d c 7 5 (by norm_num) (by norm_num);norm_num only[Nat.cast_ofNat] at e
    rw[hk] at e;simp only[hk,h,ne_eq,not_false_eq_true,↓reduceIte,he,←e,toNat_natCast]
 unfold p3_E p3_I;dsimp only;rw[h3,h7]
private def p3_ah (c d : ℤ) : ℤ × ℤ := p3_i (p3_E c d).2 (maninBase96 (p3_E c d).1)
private theorem p3_bt (c d : ℤ) : p3_ah c d = maninSymbol189 c d := by unfold p3_ah;rw[p3_ar];rfl
private theorem p3_a4 (c d : ℤ) : (p3_E c d).1 < 96 := by
 unfold p3_E;cases (c%3).toNat <;> cases (c%7).toNat <;> simp only <;> omega
private noncomputable def p3_z (i : ℕ) : ℂ :=
 if i<96 then 3*p3_ad i-p3_b (maninBase96 i)*p3_p else 0
private theorem p3_P {c d} (h : Int.gcd (Int.gcd c d) 189 = 1) :
 p3_b (p3_E c d).2 * p3_z (p3_E c d).1 = 3 * p3_c c d - p3_b (p3_ah c d) * p3_p := by
 unfold p3_z p3_ah;rw[if_pos (p3_a4 c d),p3_ar,p3_aH h,p3_Z];ring1
private def p3_T : ℕ → ℤ → ℤ → List (ℤ × ℤ)
 | 0,c,d=>[(c,d),(-d,c)]
 | 1,c,d=>[(c,d),(d,-c-d),(-c-d,c)]
 | _,c,d=>[(c,2*d),(2*c,d),(c+d,2*d),(2*c,c+d)]
private def p3_0 : List (ℤ × ℤ) → ℤ × ℤ
 | []=>(0,0)
 | x :: xs=>p3_J (p3_ah x.1 x.2) (p3_0 xs)
private noncomputable def p3_1 : List (ℤ × ℤ) → ℂ
 | []=>0
 | x :: xs=>p3_b (p3_E x.1 x.2).2*p3_z (p3_E x.1 x.2).1+p3_1 xs
private theorem p3_bT (k : ℕ) {c d} (h : Int.gcd (Int.gcd c d) 189 = 1)
 (hz : p3_0 (p3_T k c d) = (0, 0)) : p3_1 (p3_T k c d) = 0 := by
 have he0:p3_b (0,0)=0:=by simp[p3_b,eisensteinToComplex]
 have hc0:p3_b (p3_0 (p3_T k c d))=0:=hz.symm▸he0;rcases k with _ | _ | _
 · have h2:Int.gcd (Int.gcd (-d) c) 189=1:=by
    simp only[Int.gcd] at h ⊢;rwa[Int.natAbs_neg,Nat.gcd_comm d.natAbs]
   simp only[p3_T,p3_0,p3_aa,p3_1,p3_P h,p3_P h2,he0] at hc0 ⊢
   linear_combination (3:ℂ)*(p3_br h).1-p3_p*hc0
 · have h2:=p3_ae (x:=d) (y:=-c-d) h fun _ _ a b =>
    ⟨by simpa using dvd_sub (dvd_neg.mpr b) a,a⟩
   have h3:=p3_ae (x:=-c-d) (y:=c) h fun _ _ a b =>
    ⟨b,by simpa using dvd_sub (dvd_neg.mpr a) b⟩
   simp only[p3_T,p3_0,p3_aa,p3_1,p3_P h,p3_P h2,p3_P h3,he0] at hc0 ⊢
   linear_combination (3:ℂ)*(p3_br h).2-p3_p*hc0
 · obtain⟨h1,h2,h3,h4⟩:=p3_bs h
   simp only[p3_T,p3_0,p3_aa,p3_1,p3_P h1,p3_P h2,p3_P h3,p3_P h4,he0] at hc0 ⊢
   linear_combination (3:ℂ)*p3_bR h-p3_p*hc0
private noncomputable def p3_F : List (ℕ × (ℤ × ℤ)) → ℂ
 | []=>0
 | x :: xs=>p3_b x.2*p3_z x.1+p3_F xs
private def p3_Q (r : ℕ) : List (ℕ × (ℤ × ℤ)) → ℤ × ℤ
 | []=>(0,0)
 | x :: xs=>match x.1==r with | true=>p3_J x.2 (p3_Q r xs) | false=>p3_Q r xs
private def p3_C (r : ℕ) : List (ℕ × (ℤ × ℤ)) → List (ℕ × (ℤ × ℤ))
 | []=>[]
 | x :: xs=>match x.1==r with | true=>p3_C r xs | false=>x :: p3_C r xs
private theorem p3_aI (r : ℕ) (ts : List (ℕ × (ℤ × ℤ))) :
 p3_F ts = p3_b (p3_Q r ts) * p3_z r + p3_F (p3_C r ts) := by
 induction ts with
 | nil=>simp[p3_F,p3_Q,p3_C,p3_b,eisensteinToComplex]
 | cons x xs ih =>
  simp only[p3_F,ih,p3_Q,p3_C];cases hx:(x.1==r)
  · simp only[p3_F];ring1
  · rw[p3_s.mp hx,p3_aa];ring1
private def p3_aJ : List ℕ := [
 409602,317841,397536,507450,507749,397639,317346,317251,507135,409605,316733,396640,396934,316847,
 506531,506432,393930,393825,409608,313421,409606,503617,393352,393243,399554,399426,509118,319016,
 319342,509228,398924,398838,409690,489561,508273,409609,318670,409607,396571,409691,396345,396222,
 505948,315819,409611,506020,395753,395627,398755,398623,508329,318244,409603,409613,409614,398037,
 498058,496660,398662,489568,318263,409610,418357,398083,228066,508272,488764,498274,599569,308676,
 409604,409689,608087,417780,307884,307867,497779,497885,409686,409600,409688,409615,498675,308677,
 409612,409601,508781,409682,418992,419493,419156,499465,419359,409695,409694,409678]
private def p3_q (i : ℕ) : ℕ × ℕ × (ℤ × ℤ) :=
 let n:=p3_aJ.getD i 409699;let u:=n/10000
 (n%100,n/100%100,((u/9:ℕ)-4,(u%9:ℕ)-4))
private theorem p3_a5 {i} (h : (p3_q i).1 < 96) : i < 96 := by
 by_contra hg;rw[p3_q,List.getD_eq_getElem?_getD,List.getElem?_eq_none
  (by rw[show p3_aJ.length=96 from rfl];omega)] at h;norm_num at h
private def p3_U : ℕ → ℕ → ℕ → ℕ × (ℤ × ℤ)
 | 0,_,i=>(i,(1,0))
 | f+1,t,i=>match ((p3_q i).1+1).ble t with
  | true=>let r:=p3_U f t (p3_q i).2.1;(r.1,p3_i (p3_q i).2.2 r.2)
  | false=>(i,(1,0))
private def p3_as (t : ℕ) : List (ℤ × ℤ) → List (ℕ × (ℤ × ℤ))
 | []=>[]
 | x :: xs=>let d:=p3_E x.1 x.2;let s:=p3_U 6 t d.1
  (s.1,p3_i d.2 s.2) :: p3_as t xs
private def p3_a6 (t : ℕ) : ℕ := [
 79,85,0,52,70,9,20,37,18,35,61,44,84,53,54,81,27,21,26,43,45,19,41,49,30,17,25,47,29,50,16,14,15,
 10,12,8,2,55,31,5,11,1,28,23,51,40,6,13,42,4,3,7,22,46,24,48,90,62,56,92,57,33,58,60,66,91,64,75,
 59,68,36,38,65,34,67,82,69,83,95,76,73,86,87,63,74,77,78,72,80,71,32,39,88,89,94,93].getD t 0
private def p3_a7 (t : ℕ) (s : ℕ × ℤ × ℤ) : Bool :=
 let (k,c,d):=s;let p:=p3_a6 t;let x:=p3_q p;let L:=p3_T k c d
 let t1:=p3_C 96 (p3_as t L);let cp:=p3_Q p t1;let t2:=p3_C p t1
 (c.natAbs%3+d.natAbs%3 != 0)&&(c.natAbs%7+d.natAbs%7 != 0)&&(x.1==t) &&
  (p3_0 L==(0,0))&&(cp != (0,0)) &&
  ((x.2.1==96)||(p3_Q x.2.1 t2==eisensteinSub (0,0) (p3_i cp x.2.2))) &&
  match p3_C x.2.1 t2 with
  | []=>true
  | y :: ys=>(p3_Q y.1 (y :: ys)==(0,0))&&(p3_C y.1 (y :: ys)).isEmpty
private def p3_2 (i : ℕ) : Prop :=
 p3_z i=p3_b (p3_q i).2.2*p3_z (p3_q i).2.1
private def p3_at (t : ℕ) : Prop := ∀ i,(p3_q i).1<t → p3_2 i
private theorem p3_bu {t} (ht : p3_at t) (f : ℕ) :
 ∀ i, p3_b (p3_U f t i).2 * p3_z (p3_U f t i).1 = p3_z i := by
 induction f with
 | zero=>intro i;simp[p3_U,p3_b,eisensteinToComplex]
 | succ f ih =>
  intro i;unfold p3_U;cases hm:((p3_q i).1+1).ble t
  · simp[p3_b,eisensteinToComplex]
  · dsimp only;rw[p3_Z,mul_assoc,ih,←ht i (Nat.ble_eq.mp hm)]
private theorem p3_bU (h96 : p3_z 96 = 0) {t k c d}
 (W : p3_a7 t (k, c, d) = true) : ∃ p, (p3_q p).1 = t ∧ (p3_at t → p3_2 p) := by
 let p:=p3_a6 t;unfold p3_a7 at W;simp only[p3_n,Bool.or_eq_true,p3_s,bne_iff_ne] at W
 rcases W with ⟨⟨⟨⟨⟨⟨g1,g2⟩,g3⟩,g4⟩,g5⟩,g7⟩,g8⟩;refine⟨p,g3,fun ht=>?_⟩
 let q:=(p3_q p).2.1;let ca:=(p3_q p).2.2;let L:=p3_T k c d
 let t1:=p3_C 96 (p3_as t L);let cp:=p3_Q p t1;let t2:=p3_C p t1
 have mP : ∀ M,p3_1 M=p3_F (p3_as t M):=fun M=>by
  induction M with
  | nil=>rfl
  | cons x xs ih=>simp only[p3_1,p3_as,p3_F,ih,p3_Z,mul_assoc,p3_bu ht 6]
 have Z:=p3_bT k (p3_aq fun r hr a b=>by
  have:=Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp a)
  have:=Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp b)
  rcases hr with rfl | rfl <;> omega) g4
 rw[mP L,p3_aI 96,h96,mul_zero,zero_add] at Z;change p3_F t1=0 at Z
 rw[p3_aI p t1] at Z;change p3_b cp*p3_z p+p3_F t2=0 at Z
 rw[p3_aI q t2,show p3_F (p3_C q t2)=0 by
  cases hs:p3_C q t2 with
  | nil=>rfl
  | cons x xs =>
   rw[hs,p3_n,p3_s,List.isEmpty_iff] at g8
   rw[p3_aI x.1,g8.1,g8.2];simp[p3_F,p3_b,eisensteinToComplex],add_zero] at Z
 rcases g7 with hq | hq
 · change q=96 at hq;rw[hq,h96,mul_zero,add_zero] at Z;unfold p3_2
   change _=_*p3_z q;rw[hq,h96,mul_zero];exact (mul_eq_zero.mp Z).resolve_left (mt p3_ap g5)
 · rw[hq,show p3_b (eisensteinSub (0,0) (p3_i cp ca)) =
    -(p3_b cp*p3_b ca) by
     rw[←p3_Z];simp only[eisensteinSub,p3_b,eisensteinToComplex];push_cast;ring1] at Z
   exact mul_left_cancel₀ (mt p3_ap g5) (by linear_combination Z)
private def p3_bv : ℕ → List (ℕ × ℤ × ℤ) → Bool
 | _,[]=>true
 | t,s :: ss=>p3_a7 t s&&p3_bv (t+1) ss
private def p3_a8 : ℕ → Bool
 | 0=>true
 | i+1=>((p3_U 6 96 i).1==96)&&p3_a8 i
private def p3_bw : List (ℕ × ℤ × ℤ) := [
 (0,0,1),(0,3,1),(1,0,1),(0,1,1),(2,1,21),(0,1,11),(2,0,1),(0,1,2),(1,1,1),(0,2,1),(1,2,1),(0,2,3),
 (2,1,3),(0,1,6),(0,1,3),(0,1,4),(0,3,2),(0,4,1),(0,1,5),(0,5,1),(0,2,5),(0,3,4),(0,4,3),(0,5,2),
 (0,6,1),(0,1,7),(0,3,5),(0,5,3),(0,7,1),(0,1,8),(0,2,7),(0,4,5),(0,5,4),(0,7,2),(0,1,9),(0,3,7),
 (0,7,3),(0,9,1),(0,1,10),(0,2,9),(0,3,8),(0,4,7),(0,6,5),(0,7,4),(0,9,2),(0,10,1),(0,11,1),(0,4,9),
 (0,9,4),(0,7,9),(0,1,20),(0,2,19),(0,1,21),(0,21,1),(1,1,2),(1,2,3),(1,1,6),(1,3,5),(1,1,10),
 (1,1,20),(1,3,1),(1,1,5),(1,2,19),(2,3,1),(2,6,7),(2,9,10),(2,21,1),(1,10,1),(2,1,2),(2,4,1),
 (2,15,1),(2,1,12),(2,8,5),(1,4,1),(1,1,4),(2,10,3),(1,5,3),(1,9,1),(2,9,4),(2,5,8),(2,8,11),
 (1,3,4),(1,1,9),(1,4,5),(1,5,4),(1,2,7),(2,7,9),(1,7,2),(1,2,5),(1,1,7),(1,4,3),(1,6,1),(1,1,3),
 (1,5,1)]
private theorem p3_bV (i : ℕ) (h : i < 96) : 3 * p3_ad i = p3_b (maninBase96 i) * p3_p := by
 have h96:p3_z 96=0:=by simp[p3_z]
 have sT : ∀ ss t,p3_bv t ss=true→∀ u,t≤u → u<t+ss.length →
  ∃ p,(p3_q p).1=u∧(p3_at u → p3_2 p):=fun ss=>by
  induction ss with
  | nil=>intro _ _ _ _ h2;simp at h2;omega
  | cons s ss ih =>
   rcases s with ⟨k,c,d⟩;intro t ha u h1 h2;simp only[List.length_cons] at h2
   obtain⟨hc,hr⟩:=Bool.and_eq_true_iff.mp ha
   exact (show u=t∨t+1≤u by omega).elim (fun e=>e▸p3_bU h96 hc)
    fun g=>ih (t+1) hr u g (by omega)
 have eX : ∀ u<96,∃ p,(p3_q p).1=u∧(p3_at u → p3_2 p):=fun u hu=>by
  rcases (show u=0∨u=1∨2≤u by omega) with rfl | rfl | h2
  · refine⟨79,rfl,fun _=>?_⟩;have hv:=p3_aH (c:=0) (d:=1) rfl
    rw[←p3_ar,show p3_E 0 1=(79,(1,0)) from rfl,
     show p3_b (1,0)=1 by simp[p3_b,eisensteinToComplex],one_mul] at hv
    have h79 : maninBase96 79 = (-1, -2) := rfl
    have hq79 : p3_q 79 = (0, 96, (0, 0)) := rfl
    simp only [p3_2, hq79, p3_z, show 79 < 96 by omega, show ¬(96 < 96) by omega, ↓reduceIte,
     mul_zero, ← hv, p3_a3, h79, sub_self]
  · refine ⟨85, rfl, fun _ => ?_⟩
    have h85 : maninBase96 85 = (3, 0) := rfl
    have hq85 : p3_q 85 = (1, 96, (0, 0)) := rfl
    simp only [p3_2, hq85, p3_z, show 85 < 96 by omega, show ¬(96 < 96) by omega, ↓reduceIte,
     mul_zero, p3_bS, h85, sub_self]
  · exact sT p3_bw 2 rfl u h2 (by rwa [show 2 + p3_bw.length = 96 from rfl])
 have iJ:=Finset.injOn_of_card_image_eq (f:=fun i=>(p3_q i).1)
  (le_antisymm Finset.card_image_le (Finset.card_le_card fun u hu=>by
   obtain⟨p,hp,_⟩:=eX u (Finset.mem_range.mp hu)
   exact Finset.mem_image.mpr ⟨p,Finset.mem_range.mpr (p3_a5 (hp.symm▸Finset.mem_range.mp hu)),hp⟩))
 have tA : ∀ t≤96,p3_at t:=fun t=>by
  induction t with
  | zero=>intro _ _ hi;omega
  | succ t ih =>
   intro tL i hi;have ht:=ih (by omega)
   refine (show (p3_q i).1<t∨(p3_q i).1=t by omega).elim (ht i) fun he=>?_
   obtain⟨p,hp,pE⟩:=eX t (by omega)
   exact iJ (Finset.coe_range 96▸p3_a5 (by omega))
    (Finset.coe_range 96▸p3_a5 (by omega)) (he.trans hp.symm)▸pE ht
 have rR : ∀ n,p3_a8 n=true→∀ j<n,(p3_U 6 96 j).1=96:=fun n=>by
  induction n with
  | zero=>intro _ _ hj;omega
  | succ n ih =>
   intro hn j hj;simp only[p3_a8,p3_n,p3_s] at hn
   exact (show j=n∨j<n by omega).elim (fun e=>e▸hn.1) (ih hn.2 j)
 have hi:=p3_bu (tA 96 le_rfl) 6 i
 rw[rR 96 rfl i h,h96,mul_zero] at hi;simp only[p3_z,h,↓reduceIte] at hi
 exact sub_eq_zero.mp hi.symm
private theorem p3_bW {c d} (h : Int.gcd (Int.gcd c d) 189 = 1) :
 (3 : ℂ) * p3_c c d = p3_b (maninSymbol189 c d) * p3_p := by
 rw[p3_aH h,show maninSymbol189 c d =p3_i (p3_I c d).2 (maninBase96 (p3_I c d).1) from rfl,p3_Z]
 linear_combination p3_b (p3_I c d).2 *p3_bV _ (by have:=p3_a4 c d;rwa[p3_ar] at this)
private def p3_ai (n : ℕ) : ℤ × ℤ :=
 match n%8 with | 7=>(-1,-2) | 0=>(1,2) | _=>(0,0)
private def p3_a9 : ℕ → Bool
 | 0=>true
 | n+1=>let d:=eisensteinSub (maninBase96 n) (p3_ai n)
  (d.1%3==0)&&(d.2%3==0)&&p3_a9 n
private theorem p3_bx {c d} (h : Int.gcd (Int.gcd c d) 189 = 1) :
 EisensteinDvd (3, 0) (eisensteinSub (maninSymbol189 c d) (p3_i
  ((if (7 : ℤ) ∣ c then 1 else 0) - (if (7 : ℤ) ∣ d then 1 else 0), 0) (-1, -2))) := by
 have oK : ∀ k,p3_a9 k=true→∀ m<k,let x:=eisensteinSub (maninBase96 m) (p3_ai m)
  (3:ℤ)∣x.1∧(3:ℤ)∣x.2:=fun k=>by
  induction k with
  | zero=>intro _ _ hm;omega
  | succ k ih =>
   intro hk m hm;simp only[p3_a9,p3_n,p3_s] at hk
   exact (show m=k∨m<k by omega).elim
    (fun e=>e▸⟨p3_w hk.1.1,p3_w hk.1.2⟩) (ih hk.2 m)
 let p:=p3_I c d;let p7:=p3_k c d
 obtain⟨⟨a1,ha1⟩,⟨a2,ha2⟩⟩:=oK 96 rfl p.1 (by have:=p3_a4 c d;rwa[p3_ar] at this)
 let U (z:ℤ×ℤ):=z=(1,0)∨z=(0,1)∨z=(-1,-1)
 have u3:U (p3_t c d).2:=by
  have u : ∀ q,U (p3_O q):=fun q=>by unfold p3_O;split_ifs <;> simp[U]
  unfold p3_t;split_ifs <;> exact u _
 have u7:U p7.2:=by
  have ec : ∀ x:ℤ,x%7≠0→U (eps7Int x):=fun x _=>by
   unfold eps7Int;split_ifs <;> simp_all[U]
  unfold p7 p3_k;split_ifs with hc
  · exact ec c hc
  · exact ec d fun hd=>p3_N h (Or.inr rfl) (by omega) (p3_w hd)
 have hu:U p.2:=by
  change U (p3_i (p3_t c d).2 p7.2)
  rcases u3 with e | e | e <;> rcases u7 with f | f | f <;> simp[U,e,f,p3_i,eisensteinMul]
 let T (z:ℤ×ℤ):=z=(0,0)∨z=(-1,-2)∨z=(1,2)
 have tE:p3_ai p.1=p3_i
  ((if (7:ℤ)∣c then 1 else 0)-(if (7:ℤ)∣d then 1 else 0),0) (-1,-2) ∧
  T (p3_ai p.1):=by
  unfold p3_ai;rw[show p.1%8=p7.1 by
   have h7:(p3_k c d).1<8:=(p3_bq (c:=c) (d:=d) (by
    by_contra n;exact p3_N h (Or.inr rfl) (by omega) (by omega))).1
   change ((p3_t c d).1*8+(p3_k c d).1)%8=(p3_k c d).1;omega]
  by_cases hc7:(7:ℤ)∣c
  · have nD : ¬(7:ℤ)∣d:=p3_N h (Or.inr rfl) hc7
    simp[T,p7,p3_k,Int.emod_eq_zero_of_dvd hc7,hc7,nD,p3_i,eisensteinMul]
  · have cm:c%7≠0:=mt p3_w hc7;by_cases hd7:(7:ℤ)∣d
    · obtain⟨k,rfl⟩:=hd7;simp[T,p7,p3_k,cm,hc7,mul_assoc,Int.mul_emod_right,p3_i,eisensteinMul]
    · have hl:p7.1<7:=by
       simp only[p7,p3_k,ne_eq,cm,not_false_eq_true,↓reduceIte]
       have:=Int.emod_lt_of_pos (d*(c^5%7)) (by omega : (0 : ℤ) < 7);omega
      have hn:p7.1≠0:=fun h0=>hd7 (by
       simp only[p7,p3_k,ne_eq,cm,not_false_eq_true,↓reduceIte] at h0
       have:=Int.emod_nonneg (d*(c^5%7)) (by omega)
       simpa[show d*(c^5%7)%7=0 by omega] using p3_bp cm d)
      obtain⟨k,hk,e⟩ : ∃ k<6,p7.1=k+1:=⟨p7.1-1,by omega,by omega⟩
      rw[e];interval_cases k <;> simp[T,hc7,hd7,p3_i,eisensteinMul]
 change ∃ z,eisensteinSub (p3_i p.2 (maninBase96 p.1)) _=p3_i (3,0) z;rw[←tE.1];have ht:=tE.2
 set x:=eisensteinSub (p3_i p.2 (maninBase96 p.1)) (p3_ai p.1)
 have h3:x.1%3=0∧x.2%3=0:=by
  rcases hu with e | e | e <;> rcases ht with f | f | f <;>
   simp only[x,e,f,eisensteinSub,p3_i,eisensteinMul] at * <;> omega
 refine⟨(x.1/3,x.2/3),Prod.ext ?_ ?_⟩ <;> (simp[p3_i,eisensteinMul];omega)

/-- Exact evaluation of every `eps_7`-twisted Manin symbol of `heckeTheta7` on `SL_2(Z)` in terms
of `maninSymbol189` and `cmFundamentalPeriod`, together with the universal `3`-adic Eisenstein
coboundary `maninSymbol189 c d = (-1 - 2 * omega) * (1_{7 | c} - 1_{7 | d}) (mod 3)`. -/
theorem heckeTheta7_modular_symbol_and_coboundary :
    (∀ g : Matrix (Fin 2) (Fin 2) ℤ, IsSL2Z g → g 1 0 ≠ 0 → g 1 1 ≠ 0 →
      (3 : ℂ) *
          (normalizedPeriod heckeTheta7 ((g 0 0 : ℚ) / (g 1 0 : ℚ)) -
            normalizedPeriod heckeTheta7 ((g 0 1 : ℚ) / (g 1 1 : ℚ))) =
        eisensteinToComplex (maninSymbol189 (g 1 0) (g 1 1)) * cmFundamentalPeriod) ∧
    ((3 : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I *
          ∫ y in Set.Ioi (0 : ℝ), Complex.I * heckeTheta7 ((y : ℂ) * Complex.I)) =
      eisensteinToComplex (maninSymbol189 0 1) * cmFundamentalPeriod) ∧
    ∀ c d : ℤ, Int.gcd (Int.gcd c d) 189 = 1 →
      EisensteinDvd (3, 0)
        (eisensteinSub (maninSymbol189 c d)
          (eisensteinMul
            ((if (7 : ℤ) ∣ c then (1 : ℤ) else 0) - (if (7 : ℤ) ∣ d then (1 : ℤ) else 0), 0)
            (-1, -2))) := by
  refine⟨fun g hg hc hd=>?_,?_,fun _ _=>p3_bx⟩
  · rw[←show (3:ℂ)*p3_c (g 1 0) (g 1 1) =
     eisensteinToComplex (maninSymbol189 (g 1 0) (g 1 1))*cmFundamentalPeriod from
     p3_bW (by rw[p3_aF hg];norm_num),show p3_c (g 1 0) (g 1 1)=p3_x g by
      simpa[p3_A.1.2.1] using p3_ac hg (u:=1) (by norm_num) (by simp) (by simp)]
    congr 1;unfold p3_x p3_r;simp only[p3_f,mul_zero,zero_add,Int.cast_eq_zero,
     hd,hc,↓reduceIte,p3_j,p3_9 heckeTheta7_newform.1.1]
    change _=_*(p3_o heckeTheta7 _-p3_o heckeTheta7 _);ring1
  · have hm:maninSymbol189 0 1=(-1,-2):=(p3_bt 0 1).symm.trans rfl
    have hx:=p3_D 1 0 0 1 (by norm_num)
    simp only[p3_r,p3_m,one_ne_zero,↓reduceIte,Int.cast_zero,zero_div,p3_j,p3_o,
     Rat.cast_zero,zero_add,sub_zero] at hx
    rw[hm,show 2*Real.pi*Complex.I *
     ∫ y in Set.Ioi (0:ℝ),Complex.I*heckeTheta7 (y*Complex.I)=p3_c 0 1 from hx]
    exact p3_a3

private theorem p3_by {u v : ℤ} (hv : v ≠ 0) (u7 : ¬ (7 : ℤ) ∣ u) (hv7 : (7 : ℤ) ∣ v) :
 7 ∣ ((u : ℚ) / v).den := by
 let r:ℚ:=u/v
 have hq:r.num*v=u*r.den:=by
  exact_mod_cast (div_eq_div_iff
   (Nat.cast_ne_zero.mpr r.pos.ne') (Int.cast_ne_zero.mpr hv)).mp (Rat.num_div_den r)
 exact (p3_X.dvd_mul.mp (by
  have d:=Int.natAbs_dvd_natAbs.mpr (hq▸p3_H hv7 r.num)
  rwa[Int.natAbs_mul,Int.natAbs_natCast] at d)).resolve_left (mt Int.natCast_dvd.mpr u7)
open Int in
private theorem p3_bX (n : ℕ) : ∀ r : ℚ, r.den ≤ n → ∃ z : ℤ × ℤ,
 (3 : ℂ) * normalizedPeriod p3_e r = p3_b
  (p3_J (if 7 ∣ r.den then (-1, -2) else (0, 0)) (p3_i (3, 0) z)) * p3_p := by
 induction n with
 | zero=>exact fun r hr=>absurd hr r.pos.not_ge
 | succ n ih =>
  intro r hr;by_cases hd1:r.den=1
  · exact⟨(0,0),by
     rw[if_neg (by omega),show r=r.num by
      conv_lhs=>rw[←Rat.num_div_den r,hd1,Nat.cast_one,div_one],p3_S p3_A]
     simp[p3_J,eisensteinAdd,p3_i,eisensteinMul,p3_b,eisensteinToComplex]⟩
  · let u:=r.num;let v:ℤ:=r.den;have:2≤v:=by have:=r.pos;omega
    let d0:=gcdA u v%v
    have dG:0≤d0:=emod_nonneg _ (by omega);have dL:d0<v:=emod_lt_of_pos _ (by omega)
    obtain⟨b0,hb0⟩:v∣(u*d0-1):=⟨-gcdB u v-u*(gcdA u v/v),by
     have aB:=gcd_eq_gcd_ab u v;rw[show (Int.gcd u v:ℤ)=1 by exact_mod_cast r.reduced] at aB
     linear_combination -aB+u*emod_def (gcdA u v) v⟩
    have hdet:u*d0-b0*v=1:=by linarith
    have dP:0<d0:=lt_of_le_of_ne dG fun e=>hd1 (Nat.dvd_one.mp
     (natCast_dvd_natCast.mp ⟨-b0,by
      rw[show d0=0 from e.symm,mul_zero,zero_sub] at hb0
      dsimp only[v] at hb0;linear_combination -hb0⟩))
    let r1:ℚ:=b0/d0;have dC:(d0.toNat:ℤ)=d0:=toNat_of_nonneg dG
    have dV:(r1.den:ℤ)∣d0:=by simpa only[r1,←Rat.divInt_eq_div] using Rat.den_dvd b0 d0
    obtain⟨z1,hz1⟩:=ih r1 (Nat.le_of_lt_succ ((Nat.le_of_dvd (by omega)
     (natCast_dvd_natCast.mp (dC.symm▸dV))).trans_lt
     ((ofNat_lt.mp (show (d0.toNat:ℤ)<r.den by omega)).trans_le hr)))
    have hs:=heckeTheta7_modular_symbol_and_coboundary.1 (mat2 u b0 v d0)
     (by simpa[IsSL2Z,mat2] using hdet) (show v≠0 by omega) (show d0≠0 from dP.ne')
    simp only[mat2,Fin.isValue,↓reduceIte,one_ne_zero] at hs
    change _*(normalizedPeriod p3_e _-normalizedPeriod p3_e _)=p3_b _*p3_p at hs
    rw[show (u:ℚ)/v=r from Rat.num_div_den r] at hs
    obtain⟨z2,hz2⟩:=p3_bx (c:=v) (d:=d0) (by rw[p3_aF hdet];norm_num)
    have s7:(7:ℤ)∣d0↔7∣r1.den:=⟨fun hd7=>p3_by dP.ne' (fun h7=>absurd
     (hdet▸dvd_sub (p3_H hd7 u) (p3_K h7 v)) (by norm_num)) hd7,
     fun h7=>(natCast_dvd_natCast.mpr h7).trans dV⟩
    refine⟨p3_J z1 z2,?_⟩
    rw[show (3:ℂ)*normalizedPeriod p3_e r=(p3_b (maninSymbol189 v d0)
     + p3_b (p3_J (if 7∣r1.den then (-1,-2) else (0,0))
      (p3_i (3,0) z1)))*p3_p by linear_combination hs+hz1,
     ←p3_aa];congr 2
    have h1:=congr_arg Prod.fst hz2;have h2:=congr_arg Prod.snd hz2
    simp only[show (7:ℤ)∣v↔7∣r.den from natCast_dvd_natCast,s7] at h1 h2
    by_cases a:7∣r.den <;> by_cases b:7∣r1.den <;>
     simp only[a,b,↓reduceIte,eisensteinSub,p3_i,eisensteinMul,p3_J,eisensteinAdd] at h1 h2 ⊢ <;>
     exact Prod.ext (by omega) (by omega)

/-- Exact `Z[omega]`-integrality of `P_{f_psi}(r) / Omega` when `7` does not divide `den(r)`, and
universal `3`-adic nonvanishing `P_{f_psi}(r) / Omega in (-1 - 2 * omega) / 3 + Z[omega]` when
`7` divides `den(r)`. -/
theorem heckeTheta7_rational_period_dichotomy (r : ℚ) :
    (¬ 7 ∣ r.den →
      ∃ z : ℤ × ℤ,
        normalizedPeriod heckeTheta7 r = eisensteinToComplex z * cmFundamentalPeriod) ∧
    (7 ∣ r.den →
      (∃ z : ℤ × ℤ,
        (3 : ℂ) * normalizedPeriod heckeTheta7 r =
          eisensteinToComplex (eisensteinAdd (-1, -2) (eisensteinMul (3, 0) z)) *
            cmFundamentalPeriod) ∧
      normalizedPeriod heckeTheta7 r ≠ 0) := by
  obtain⟨z,hz⟩:=p3_bX r.den r le_rfl
  change (3:ℂ)*normalizedPeriod heckeTheta7 r =
   eisensteinToComplex (eisensteinAdd _ (eisensteinMul _ _))*cmFundamentalPeriod at hz
  refine⟨fun hn=>⟨z,mul_left_cancel₀ three_ne_zero ?_⟩,
   fun hd=>⟨⟨z,by simpa[hd] using hz⟩,fun h0=>?_⟩⟩
  · simpa[hn,show eisensteinAdd (0,0) (eisensteinMul (3,0) z)=eisensteinMul (3,0) z by
     simp[eisensteinAdd],show eisensteinToComplex (eisensteinMul (3,0) z) =
     3*eisensteinToComplex z by simp[eisensteinMul,eisensteinToComplex];ring,mul_assoc] using hz
  · simp only[hd,↓reduceIte,h0,mul_zero] at hz
    have hp:=congr_arg Prod.fst (p3_ap
     ((mul_eq_zero.mp hz.symm).resolve_right cmFundamentalPeriod_ne_zero))
    simp only[eisensteinAdd,eisensteinMul] at hp;omega

private theorem p3_V (k : ℤ) (r : ℚ) : oldformCuspPeriod heckeTheta7 7 k r = 0 ↔ normalizedPeriod
  heckeTheta7 (r * 7 ^ k) = 0 := by
 simpa using p3_bj heckeTheta7_newform.1.1 (p:=7) (by norm_num) k r
private theorem p3_ba {b : ℤ} (hb : b ≠ 0) :
 ∃ b0 : ℤ, b = (7 : ℤ) ^ b.natAbs.factorization 7 * b0 ∧ ¬ (7 : ℤ) ∣ b0 := by
 let e:=b.natAbs.factorization 7;let m:=b.natAbs/7^e
 have nD:=Nat.not_dvd_ordCompl p3_X (Int.natAbs_ne_zero.mpr hb)
 have hp:7^e*m=b.natAbs:=Nat.mul_div_cancel' (Nat.ordProj_dvd b.natAbs 7)
 rcases Int.natAbs_eq b with h | h
 · exact⟨m,by conv_lhs=>rw[h,←hp];simp,fun h7=>nD (by exact_mod_cast h7)⟩
 · exact⟨-m,by
    change b=7^e * -m;rw[h,←hp];push_cast;ring,fun h7=>nD (by exact_mod_cast dvd_neg.mp h7)⟩
private theorem p3_au {m x y : ℤ} (h : m ∣ (x - y)) (k : ℕ) : m ∣ (x ^ k - y ^ k) :=
 h.trans (sub_dvd_pow_sub_pow x y k)
private theorem p3_bz {m : ℤ} {P : ℕ} (hm : m ∣ ((7 : ℤ) ^ P - 1)) (n : ℕ) :
 m ∣ ((7 : ℤ) ^ n - (7 : ℤ) ^ (n % P)) := by
 rw[show (7:ℤ)^n=7^(P*(n/P)+n%P) by rw[Nat.div_add_mod],pow_add,pow_mul,←sub_one_mul]
 exact p3_K (by simpa using p3_au hm (n/P)) _
private theorem p3_aj {g} {e j : ℕ} {b0 : ℤ} (hb : g 0 1 = (7 : ℤ) ^ e * b0) :
 cuspRational g * (7 : ℚ) ^ ((j : ℤ) - e) = (((7 : ℤ) ^ j * b0 : ℤ) : ℚ) / g 1 1 := by
 unfold cuspRational;rw[hb,zpow_sub₀ (by norm_num),zpow_natCast,zpow_natCast]
 have:(7:ℚ)^e≠0:=pow_ne_zero e (by norm_num);push_cast;field_simp
private theorem p3_av {a1 a2 d : ℤ} (hd : d ≠ 0) (h : d ∣ (a1 - a2)) :
 normalizedPeriod p3_e ((a1 : ℚ) / d) = normalizedPeriod p3_e ((a2 : ℚ) / d) := by
 obtain⟨q,hq⟩:=h;have:(d:ℚ)≠0:=Int.cast_ne_zero.mpr hd
 rw[show (a1:ℚ)/d=(a2:ℚ)/d+q by
  rw[show a1=a2+d*q by linarith];push_cast;field_simp,p3_aZ p3_A]
private theorem p3_bA (d : ℤ) (P : ℕ) (hd : d ≠ 0) (X : P < 2048)
 (h : p3_l 11 7 d.natAbs P = 1) : d ∣ ((7 : ℤ) ^ P - 1) := by
 have h1:(7:ℤ)^P%d.natAbs=1:=by have z:=p3_Y 7 d.natAbs P X;rw[h] at z;exact z.symm
 have dA:(1:ℤ)<d.natAbs:=by
  by_contra hl;have:=Int.natAbs_pos.mpr hd
  rw[show (d.natAbs:ℤ)=1 by omega,Int.emod_one] at h1;norm_num at h1
 exact Int.natAbs_dvd.mp (p3_w
  (by rw[Int.sub_emod,h1,Int.emod_eq_of_lt (by norm_num) dA,sub_self];rfl))

/-- Universal negative-exponent obstruction (`k < -v_7(b)`) and exact finite-orbit criterion for
vanishing of `int_0^{gamma 0} f_psi(7^k * tau) dtau` over all `gamma in Gamma_1(189)` with
`b != 0`. -/
theorem heckeTheta7_oldform_zero_period_iff
    (gamma : Matrix (Fin 2) (Fin 2) ℤ) (hg : InGamma1 189 gamma) (hb : gamma 0 1 ≠ 0) :
    (∀ k : ℤ, k < -(((gamma 0 1).natAbs.factorization 7 : ℕ) : ℤ) →
      oldformCuspPeriod heckeTheta7 7 k (cuspRational gamma) ≠ 0) ∧
    ((∃ k : ℤ, oldformCuspPeriod heckeTheta7 7 k (cuspRational gamma) = 0) ↔
      ∃ j : ℕ, j < (gamma 1 1).natAbs ∧
        oldformCuspPeriod heckeTheta7 7
          ((j : ℤ) - (((gamma 0 1).natAbs.factorization 7 : ℕ) : ℤ))
          (cuspRational gamma) = 0) := by
  let d:=gamma 1 1;let e:=(gamma 0 1).natAbs.factorization 7
  obtain⟨b0,hb0,nB⟩:=p3_ba hb;have d9:(189:ℤ)∣(d-1):=hg.2.2
  have Y:d≠0:=fun h0=>by rw[h0] at d9;norm_num at d9
  have hd7 : ¬(7:ℤ)∣d:=fun h7=>absurd (dvd_sub h7 (dvd_trans (by norm_num) d9)) (by norm_num)
  have hneg : ∀ k:ℤ,k < -(e:ℤ) → oldformCuspPeriod heckeTheta7 7 k (cuspRational gamma)≠0 :=
   fun k hk h0=>by
    rw[p3_V] at h0;let s:=(-(e:ℤ)-k).toNat;have:(7:ℚ)^e≠0:=pow_ne_zero e (by norm_num)
    have:(7:ℚ)^s≠0:=pow_ne_zero s (by norm_num);have:(d:ℚ)≠0:=Int.cast_ne_zero.mpr Y
    exact ((heckeTheta7_rational_period_dichotomy _).2 ((show cuspRational gamma*(7:ℚ)^k =
     (b0:ℚ)/((7:ℤ)^s*d:ℤ) by
     unfold cuspRational;change (gamma 0 1:ℚ)/d*_=_
     rw[hb0,show k = -(e:ℤ)-s by
      omega,zpow_sub₀ (by norm_num),zpow_neg,zpow_natCast,
       zpow_natCast];push_cast;field_simp;ring1)▸p3_by (mul_ne_zero
       (pow_ne_zero s (by norm_num)) Y) nB
       (p3_K (dvd_pow_self 7 (by omega)) d))).2 h0
  refine⟨hneg,⟨fun ⟨k,hk⟩=>?_,fun ⟨j,_,hj⟩=>⟨j-e,hj⟩⟩⟩
  have gE : -(e:ℤ)≤k:=le_of_not_gt fun hl=>hneg k hl hk;let J:=(k+e).toNat;by_cases dA:d.natAbs<2
  · have h1:d.natAbs=1:=by have:=Int.natAbs_pos.mpr Y;omega
    have hd1:d=1:=by
     have z:=(Int.natAbs_eq d).resolve_right fun h=>by rw[h1] at h;rw[h] at d9;norm_num at d9
     simpa[h1] using z
    refine⟨0,by omega,(p3_V _ _).mpr ?_⟩;rw[p3_aj hb0,show gamma 1 1=1 from hd1]
    simp only[pow_zero,one_mul,Int.cast_one,div_one];exact p3_S p3_A b0
  · obtain⟨n,hn⟩ : ∃ n,d.natAbs=n+2:=⟨d.natAbs-2,by omega⟩
    let u:=ZMod.unitOfCoprime 7 (p3_X.coprime_iff_not_dvd.mpr fun h =>
     hd7 (Int.natCast_dvd.mpr (hn▸h)))
    let m:=orderOf u;have hm1:=orderOf_pos u;have hm:=congr_arg Units.val (pow_orderOf_eq_one u)
    simp only[u,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Units.val_one,←Nat.cast_pow] at hm
    rw[←Nat.cast_one,ZMod.natCast_eq_natCast_iff] at hm
    have mZ:d∣((7:ℤ)^m-1):=Int.natAbs_dvd.mp (hn.symm▸(Int.modEq_iff_dvd.mp
     (by exact_mod_cast hm.symm)))
    refine⟨J%m,(Nat.mod_lt J hm1).trans (hn.symm▸(Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
     (orderOf_dvd_of_pow_eq_one ((ZMod.card_units_eq_totient
       (n+2)▸pow_card_eq_one:u^_=1)))).trans_lt (Nat.totient_lt _ (by omega))),?_⟩
    rw[p3_V] at hk ⊢;rw[show k=(J:ℤ)-e by omega,p3_aj hb0] at hk
    rw[p3_aj hb0];exact (p3_av Y (by
     rw[←sub_mul];exact p3_K (p3_bz mZ J) b0)).symm.trans hk

private def p3_bB : ℕ → ℕ → ℕ → ℤ × ℤ
 | 0,_,_ | _,_,0=>(1,0)
 | f+1,a,b=>let r:=p3_bB f b (a%b);(r.2,r.1-(a/b:ℕ)*r.2)
private def p3_bC (a c : ℤ) : ℤ × ℤ :=
 let m:=c.natAbs;let x:=(p3_bB 16 a.natAbs m).1;let d0:=(match a with | .negSucc _=>-x | _=>x)%(m:ℤ)
 let d:=match (m+1).ble (2*d0.toNat) with | true=>d0-m | false=>d0
 ((a*d-1)/c,d)
private def p3_3 : ℕ → ℤ → ℤ → (ℤ × ℤ) × Bool
 | 0,_,_=>((0,0),false)
 | f+1,a,c=>match (c==1)||(c==-1) with
  | true=>((0,0),true)
  | false=>let p:=p3_bC a c
   match (a*p.2-p.1*c==1)&&(p.2 != 0) with
   | true=>let r:=p3_3 f p.1 p.2;(p3_J (p3_ah c p.2) r.1,r.2)
   | false=>((0,0),false)
private theorem p3_bD {a c : ℤ} {z : ℤ × ℤ} (hc : c ≠ 0)
 (hz : p3_3 8 a c = ((3 * z.1, 3 * z.2), true)) :
 normalizedPeriod p3_e ((a : ℚ) / c) = p3_b z * p3_p := by
 have he : ∀ f (u v:ℤ),v≠0→(p3_3 f u v).2=true →
  (3:ℂ)*normalizedPeriod p3_e ((u:ℚ)/v) =
   p3_b (p3_3 f u v).1*p3_p:=fun f=>by
  induction f with
  | zero=>intro _ _ _ h;cases h
  | succ f ih =>
   intro u v hv h;unfold p3_3 at h ⊢;cases h1:((v==1)||(v==-1))
   · simp only[h1] at h ⊢;let p:=p3_bC u v;cases hm:((u*p.2-p.1*v==1)&&(p.2 != 0))
     · simp[p,hm] at h
     · simp only[p,hm] at h ⊢;simp only[p3_n,p3_s,bne_iff_ne] at hm
       have hs:=heckeTheta7_modular_symbol_and_coboundary.1 (mat2 u p.1 v p.2)
        (by simpa[IsSL2Z,mat2] using hm.1) hv hm.2
       simp only[mat2,Fin.isValue,↓reduceIte,one_ne_zero] at hs;rw[p3_aa,p3_bt]
       change _*(normalizedPeriod p3_e _-normalizedPeriod p3_e _) =p3_b _*p3_p at hs
       linear_combination hs+ih p.1 p.2 hm.2 h
   · simp only[p3_b,eisensteinToComplex,Int.cast_zero,zero_mul,add_zero]
     rcases (by simpa[p3_s] using h1:v=1∨v = -1) with rfl | rfl
     · simpa using p3_S p3_A u
     · rw[show (u:ℚ)/(-1:ℤ)=(-u:ℤ) by push_cast;ring1];simpa using p3_S p3_A (-u)
 have h0:=he 8 a c hc (by rw[hz])
 rw[hz,show p3_b (3*z.1,3*z.2)=3*p3_b z by
  simp only[p3_b,eisensteinToComplex,Int.cast_mul,Int.cast_ofNat];ring,mul_assoc] at h0
 exact mul_left_cancel₀ three_ne_zero h0
private def p3_aK (d : ℤ) (bn : ℕ) (f : ℕ → ℤ × ℤ) : ℕ → Bool
 | 0=>true
 | j+1=>let m:=d.natAbs;let z:=f j
  (z != (0,0))&&(j+1).ble 2048&&(p3_3 8 (p3_l 11 7 m j*(bn%m)%m:ℕ) d ==
   ((3*z.1,3*z.2),true))&&p3_aK d bn f j
private theorem p3_bE (g : Matrix (Fin 2) (Fin 2) ℤ) (o : ℕ) (f : ℕ → ℤ × ℤ)
 (hb : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 == 1) && (g 1 0 % 189 == 0) && ((g 0 0 - 1) % 189 == 0) &&
  ((g 1 1 - 1) % 189 == 0) && (1 : ℕ).ble (g 0 1).toNat && (g 0 1 % 7 != 0) &&
  (g 1 1 != 0) && (1 : ℕ).ble o && (o + 1).ble 2048 && (p3_l 11 7 (g 1 1).natAbs o == 1) &&
  p3_aK (g 1 1) (g 0 1).toNat f o) = true) (hf : ∀ n, f (n % o) = f n) :
 InGamma1 189 g ∧ (∀ k : ℤ, 0 ≤ k → normalizedPeriod p3_e (cuspRational g * (7 : ℚ) ^ k) =
  p3_b (f k.toNat) * p3_p) ∧ ∀ k : ℤ, oldformCuspPeriod p3_e 7 k (cuspRational g) ≠ 0 := by
 have h0:=hb;simp only[p3_n,p3_s,bne_iff_ne,Nat.ble_eq] at h0
 rcases h0 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd,hc⟩,ha⟩,h1⟩,bP⟩,b7⟩,Y⟩,ho1⟩,oL⟩,o7⟩,rL⟩
 have hg:InGamma1 189 g:=⟨⟨hd,p3_w hc⟩,p3_w ha,p3_w h1⟩;have bE:((g 0 1).toNat:ℤ)=g 0 1:=by omega
 have hs : ∀ m,p3_aK (g 1 1) (g 0 1).toNat f m=true→∀ j<m,f j≠(0,0) ∧
  normalizedPeriod p3_e ((((7:ℤ)^j*(g 0 1).toNat:ℤ):ℚ)/g 1 1) =
   p3_b (f j)*p3_p:=fun m=>by
  induction m with
  | zero=>intro _ _ l;omega
  | succ m ih =>
   intro hm j l;simp only[p3_aK,p3_n,p3_s,bne_iff_ne,Nat.ble_eq] at hm
   refine (show j=m∨j<m by omega).elim (fun e=>e▸⟨hm.1.1.1,?_⟩) (ih hm.2 j)
   rw[p3_av Y (a2:=(p3_l 11 7 (g 1 1).natAbs m *((g 0 1).toNat%(g 1 1).natAbs)%(g 1 1).natAbs:ℕ))
    (Int.natAbs_dvd.mp (p3_w (by
     rw[Int.sub_emod,Int.natCast_emod,Nat.cast_mul,p3_Y 7 _ m hm.1.1.2,
      Nat.cast_ofNat,Int.natCast_emod,←Int.mul_emod,Int.emod_emod,sub_self];rfl)))]
   exact p3_bD Y hm.1.2
 have ho : ∀ k:ℤ,0≤k → normalizedPeriod p3_e (cuspRational g*(7:ℚ)^k) =
  p3_b (f k.toNat)*p3_p:=fun k hk=>by
  conv_lhs=>rw[show k=(k.toNat:ℤ)-(0:ℕ) by omega]
  rw[p3_aj (by simp:g 0 1=7^0*g 0 1),←bE,p3_av Y (by
   rw[←sub_mul];exact p3_K (p3_bz (p3_bA _ o Y oL o7) _) _),(hs o rL _ (Nat.mod_lt _ ho1)).2,hf]
 refine⟨hg,ho,fun k=>?_⟩;by_cases hk:0≤k
 · refine (p3_V k _).not.mpr ?_;change normalizedPeriod p3_e _≠0;rw[ho k hk]
   exact mul_ne_zero (mt p3_ap (hf _▸(hs o rL _ (Nat.mod_lt _ ho1)).1))
    cmFundamentalPeriod_ne_zero
 · exact (heckeTheta7_oldform_zero_period_iff g hg (by omega)).1 k
    (by
     rw[Nat.factorization_eq_zero_of_not_dvd fun z=>b7 (Int.emod_eq_zero_of_dvd
      (Int.natCast_dvd.mpr z))];omega)

/-- Exact `12`-periodic orbit evaluation and unconditional nonvanishing for every `k in Z` at the
minimal positive-denominator counterexample `gammaMinPos = [[190, 51], [7749, 2080]]` in
`Gamma_1(189)`. -/
theorem heckeTheta7_gammaMinPos_all_nonzero :
    InGamma1 189 gammaMinPos ∧
      (∀ k : ℤ, 0 ≤ k →
        normalizedPeriod heckeTheta7 (cuspRational gammaMinPos * (7 : ℚ) ^ k) =
          eisensteinToComplex (orbitPos12 k.toNat) * cmFundamentalPeriod) ∧
      ∀ k : ℤ, oldformCuspPeriod heckeTheta7 7 k (cuspRational gammaMinPos) ≠ 0 := by
  exact p3_bE gammaMinPos 12 orbitPos12 rfl fun m=>by unfold orbitPos12;simp

/-- Infinite family `T^m * gammaMinPos` (`m in Z`) of matrices in `Gamma_1(189)` with pairwise
distinct rational cusps `m + 51 / 2080` and nonvanishing oldform periods for all `k in Z`. -/
theorem heckeTheta7_infinite_counterexample_family :
    Function.Injective
      (fun m : ℤ => cuspRational (mat2 (190 + 7749 * m) (51 + 2080 * m) 7749 2080)) ∧
    ∀ m : ℤ,
      InGamma1 189 (mat2 (190 + 7749 * m) (51 + 2080 * m) 7749 2080) ∧
      ∀ k : ℤ,
        oldformCuspPeriod heckeTheta7 7 k
          (cuspRational (mat2 (190 + 7749 * m) (51 + 2080 * m) 7749 2080)) ≠ 0 := by
  refine⟨fun a b hm=>?_,fun m=>?_⟩
  · simp only[cuspRational,mat2,Fin.isValue,↓reduceIte,one_ne_zero] at hm
    have:51+2080*a=51+2080*b:=by
     exact_mod_cast (by field_simp at hm;linarith:((51+2080*a:ℤ):ℚ)=(51+2080*b:ℤ))
    omega
  · let g:=mat2 (190+7749*m) (51+2080*m) 7749 2080
    have hg:InGamma1 189 g:=⟨⟨by simp[IsSL2Z,g,mat2];ring,by norm_num[g,mat2]⟩,
     ⟨1+41*m,by simp[g,mat2];ring⟩,by norm_num[g,mat2]⟩
    refine⟨hg,fun k h0=>?_⟩;have hb:g 0 1≠0:=by change 51+2080*m≠0;omega
    let e:=(g 0 1).natAbs.factorization 7;obtain⟨b0,hb0,_⟩:=p3_ba hb;by_cases hk:k < -(e:ℤ)
    · exact (heckeTheta7_oldform_zero_period_iff g hg hb).1 k hk h0
    · let j:=(k+e).toNat
      obtain⟨q,hq⟩:(2080:ℤ)∣((7:ℤ)^(12*e)-1):=by
       rw[pow_mul];simpa using p3_au (by norm_num:(2080:ℤ)∣(7^12-1)) e
      have pE:(7:ℤ)^(j+11*e)*7^e=7^j*7^(12*e):=by simp only[←pow_add];congr 1;ring1
      have hb0':51+2080*m=(7:ℤ)^e*b0:=hb0
      have hc:normalizedPeriod heckeTheta7 ((((7:ℤ)^j*b0:ℤ):ℚ)/(2080:ℤ)) =
       normalizedPeriod heckeTheta7 ((((7:ℤ)^(j+11*e)*51:ℤ):ℚ)/(2080:ℤ)) :=
       p3_av (by norm_num) ⟨7^(j+11*e)*m-7^j*b0*q,by
        linear_combination -(7:ℤ)^(j+11*e)*hb0'-(7:ℤ)^j*b0*hq+b0*pE⟩
      rw[p3_V,show k=(j:ℤ)-e by
       omega,p3_aj hb0,show g 1 1=2080 from rfl,hc,show (((7:ℤ)^(j+11*e)*51:ℤ):ℚ)/(2080:ℤ) =
         cuspRational gammaMinPos*(7:ℚ)^((j+11*e:ℕ):ℤ) by
         rw[zpow_natCast];simp[cuspRational,gammaMinPos,mat2];ring,←p3_V] at h0
      exact heckeTheta7_gammaMinPos_all_nonzero.2.2 _ h0

/-- Unconditional nonvanishing across all `k in Z` for the second split factor
`conj(varpi) = -2 - 3 * omega` of `p = 7` at `gammaMinNeg = [[190, -51], [-7749, 2080]]` in
`Gamma_1(189)`. -/
theorem heckeTheta7Conj_gammaMinNeg_all_nonzero :
    InGamma1 189 gammaMinNeg ∧
      ∀ k : ℤ, oldformCuspPeriod heckeTheta7Conj 7 k (cuspRational gammaMinNeg) ≠ 0 := by
  have cS : ∀ {t:ℂ},t∈UpperHalfPlaneSet →
   heckeTheta7Conj t=starRingEnd ℂ (heckeTheta7 (-starRingEnd ℂ t)):=fun {t} ht =>
   (heckeTheta7Conj_newform.1.2.1 t ht).unique ((heckeTheta7_newform.1.2.1 _
    (show 0<(-starRingEnd ℂ t).im by have:0<t.im:=ht;simp[this])).star.congr_fun
    fun n=>by
     change _=starRingEnd ℂ (heckeCoeff7 n*_);rw[map_mul,←Complex.exp_conj]
     unfold heckeCoeff7Conj;congr 2;simp only[map_mul,map_neg,map_ofNat,
      Complex.conj_ofReal,Complex.conj_I,map_natCast,RingHomCompTriple.comp_apply,
      RingHom.id_apply];ring1)
  refine⟨by refine⟨⟨?_,?_⟩,?_,?_⟩ <;> norm_num[IsSL2Z,gammaMinNeg,mat2],fun k h0=>?_⟩
  let r:=cuspRational gammaMinPos
  have oC:oldformCuspPeriod heckeTheta7Conj 7 k (-r) =
   -starRingEnd ℂ (oldformCuspPeriod heckeTheta7 7 k r):=by
   unfold oldformCuspPeriod;rw[←integral_conj,←MeasureTheory.integral_neg]
   refine MeasureTheory.setIntegral_congr_fun p3_L fun y (hy:0<y)=>?_
   have hp:0<(7:ℝ)^k*y:=mul_pos (zpow_pos (by norm_num) k) hy
   change Complex.I*(heckeTheta7Conj _-heckeTheta7Conj _) = -starRingEnd ℂ (Complex.I*(_-_))
   simp only[Nat.cast_ofNat]
   rw[cS (show 0<((((7:ℝ)^k*y:ℝ):ℂ)*Complex.I).im by
    simp[-Complex.ofReal_zpow,hp]),cS (show 0<((((7:ℝ)^k:ℝ):ℂ)*((-r:ℚ)+y*Complex.I)).im by
     simp[Complex.mul_im,-Complex.ofReal_zpow,hp])]
   simp only[Rat.cast_neg,map_mul,map_add,map_sub,map_neg,Complex.conj_ofReal,
    Complex.conj_I,show starRingEnd ℂ (r:ℂ)=r by
     rw[←Complex.ofReal_ratCast,Complex.conj_ofReal],←neg_add,mul_neg,neg_neg];ring1
  rw[show cuspRational gammaMinNeg = -r by
   norm_num[r,cuspRational,gammaMinNeg,gammaMinPos,mat2],oC,neg_eq_zero,map_eq_zero] at h0
  exact heckeTheta7_gammaMinPos_all_nonzero.2.2 k h0

private def p3_aw : ℕ → ℕ → ℕ → ℕ
 | 0,_,n=>n
 | f+1,d,n=>match n%d==0 with | true=>d | false=>p3_aw f (d+1) n
private def p3_ax (p : ℕ) : Bool := (2:ℕ).ble p&&p.ble 2048&&(p3_aw 45 2 p==p)
private theorem p3_bF {p} (h : p3_ax p = true) : Nat.Prime p := by
 simp only[p3_ax,p3_n,p3_s,Nat.ble_eq] at h
 have hm : ∀ f d,p3_aw f d p=p→∀ m,d≤m → m<d+f → m<p → p%m≠0:=fun f=>by
  induction f with
  | zero=>intro _ _ _ a b;omega
  | succ f ih =>
   intro d hf m a b c;unfold p3_aw at hf;cases hd:(p%d==0) <;> rw[hd] at hf
   · exact (show m=d∨d+1≤m by omega).elim (fun e=>e▸beq_eq_false_iff_ne.mp hd)
      fun g=>ih (d+1) hf m g (by omega) c
   · dsimp only at hf;omega
 rcases h with ⟨⟨h1,h2⟩,h3⟩;by_contra hn
 have sQ:p.minFac*p.minFac≤p:=by simpa[sq] using Nat.minFac_sq_le_self (by omega) hn
 have f2:=(Nat.minFac_prime (n:=p) (by omega)).two_le
 exact hm 45 2 h3 p.minFac f2 (lt_of_not_ge fun g=>by have:=Nat.mul_le_mul g g;omega)
  (lt_of_lt_of_le (by omega) (le_trans (Nat.mul_le_mul_right _ f2) sQ))
  (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
private theorem p3_bb {b d m : ℤ} (hd : d % m = 0) (hb : Int.gcd b d = 1)
 (hm : (1 : ℤ) < m) : b % m ≠ 0 := fun z=>by
 have hg:m∣(Int.gcd b d:ℤ) :=Int.dvd_coe_gcd (p3_w z) (p3_w hd)
 rw[hb] at hg;have:=Int.le_of_dvd one_pos hg;omega
private def p3_ay (p g : ℕ) : ℕ → ℕ → Bool
 | _,1=>true
 | 0,_=>false
 | f+1,n=>let q:=p3_aw 45 2 n
  p3_ax q&&(n%q==0)&&(p3_l 11 g p ((p-1)/q) != 1)&&p3_ay p g f (n/q)
private def p3_ak (p g : ℕ) (d : ℤ) : Bool :=
 p3_ax p&&(p3_l 11 g p (p-1)==1)&&p3_ay p g 12 (p-1)&&(d%p==0)
private theorem p3_aL (p g : ℕ) {d b : ℤ} (h : p3_ak p g d = true)
 (hb : Int.gcd b d = 1) : ∃ k : ℕ, (p : ℤ) ∣ (b - (g : ℤ) ^ k) := by
 simp only[p3_ak,p3_n,p3_s] at h;rcases h with ⟨⟨⟨pR,oP⟩,gO⟩,hdp⟩
 have hp:=p3_bF pR;have hp2:=hp.two_le
 have pL:p-1<2048:=by simp only[p3_ax,p3_n,Nat.ble_eq] at pR;omega
 have h1:g^(p-1)%p=1:=p3_a0 11 g p (p-1) pL▸oP
 have gC:g.Coprime p:=(hp.coprime_iff_not_dvd.mpr fun hd=>by
  have:=Nat.mod_eq_zero_of_dvd (dvd_pow hd (by omega:p-1≠0));omega).symm
 let u:=ZMod.unitOfCoprime g gC
 have hu : ∀ n,u^n=1↔g^n%p=1:=fun n=>by
  rw[Units.ext_iff];simp only[u,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,
   Units.val_one,←Nat.cast_pow]
  rw[←Nat.cast_one,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.one_mod_eq_one.mpr (by omega)]
 have mX : ∀ f n,p3_ay p g f n=true→∀ q,q.Prime → q∣n → g^((p-1)/q)%p≠1 :=
  fun f=>by
   induction f with
   | zero=>intro n hn q hq hd;rcases n with _ | _ | _ <;>
    [cases hn;exact absurd hd hq.not_dvd_one;cases hn]
   | succ f ih =>
    intro n hn q hq hd;rcases n with _ | _ | _
    · exact ih 0 (by simp only[p3_ay,p3_n] at hn;exact hn.2) q hq hd
    · exact absurd hd hq.not_dvd_one
    · simp only[p3_ay,p3_n,p3_s,bne_iff_ne] at hn
      exact (hq.dvd_mul.mp ((Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn.1.1.2)).symm▸hd)
       ).elim (fun a=>(p3_7 hq (p3_bF hn.1.1.1)).mp a ▸
        p3_a0 11 g p _ ((Nat.div_le_self _ _).trans_lt pL)▸hn.1.2) (ih _ hn.2 q hq)
 have ho:orderOf u=p-1:=by
  by_contra hn;let m:=(p-1)/orderOf u
  have hm:orderOf u*m=p-1:=Nat.mul_div_cancel' (orderOf_dvd_of_pow_eq_one ((hu _).mpr h1))
  set q:=m.minFac;have hq:=Nat.minFac_prime (by intro e;rw[e,mul_one] at hm;omega:m≠1)
  obtain⟨t,ht⟩:=Nat.minFac_dvd m;have he:p-1=q*(orderOf u*t):=by rw[←hm,ht];ring1
  exact mX 12 _ gO _ hq ⟨_,he⟩ ((hu _).mp
   (by rw[he,Nat.mul_div_cancel_left _ hq.pos,pow_mul,pow_orderOf_eq_one,one_pow]))
 have X : ∀ {i j},i<j → j<p-1 → g^i%p=g^j%p→False:=fun {i j} h1 h2 e=>by
  have he:u^i*u^(j-i)=u^i*1:=by
   rw[←pow_add,Nat.add_sub_of_le h1.le,mul_one];exact Units.ext (by
    simpa[u,←Nat.cast_pow,ZMod.natCast_eq_natCast_iff,Nat.ModEq] using e.symm)
  have:=Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (mul_left_cancel he));omega
 let ph:ℕ→ℕ:=(g ^ ·%p)
 have iM:(Finset.range (p-1)).image ph=Finset.Ico 1 p:=Finset.eq_of_subset_of_card_le
  (fun _ hy=>by
   obtain⟨k,_,rfl⟩:=Finset.mem_image.mp hy
   exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun z=>hp.not_dvd_one ((gC.pow_left k).gcd_eq_one
    ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero z) dvd_rfl),Nat.mod_lt _ hp.pos⟩)
  (by
   rw[Finset.card_image_of_injOn fun i hi j hj e=>by
    simp only[Finset.mem_coe,Finset.mem_range] at hi hj
    by_contra n;exact (lt_or_gt_of_ne n).elim (X · hj e) (X · hi e.symm),
    Finset.card_range,Nat.card_Ico])
 have h0:=Int.emod_nonneg b (by omega:(p:ℤ)≠0);have:=Int.emod_lt_of_pos b (by omega:(0:ℤ)<p)
 have:=p3_bb hdp hb (by omega)
 have hm1:(b%p).toNat∈Finset.Ico 1 p:=Finset.mem_Ico.mpr ⟨by omega,by omega⟩
 obtain⟨k,_,hk⟩:=Finset.mem_image.mp (iM.symm▸hm1)
 exact⟨k,p3_w (by
  rw[Int.sub_emod,show (g:ℤ)^k%p=(ph k:ℤ) by
   exact_mod_cast (Int.natCast_emod (g^k) p).symm,hk,Int.toNat_of_nonneg h0,sub_self];rfl)⟩
private theorem p3_bY (m : ℤ) {d b : ℤ} (h : ((d % 2 == 0) && ((16 : ℤ) % m == 0)) = true)
 (hb : Int.gcd b d = 1) : ∃ j k : ℕ, m ∣ (b - (-1) ^ j * 5 ^ k) := by
 simp only[p3_n,p3_s] at h;have:=p3_bb h.1 hb (by norm_num);have hm:=p3_w h.2
 have s : ∀ x:ℤ,x%4=1→∃ k:ℕ,(16:ℤ)∣(x-5^k):=fun x hx=>by
  rcases (show x%16=1∨x%16=5∨x%16=9∨x%16=13 by omega) with e | e | e | e
  · exact⟨0,by omega⟩
  · exact⟨1,by omega⟩
  · exact⟨2,by norm_num;omega⟩
  · exact⟨3,by norm_num;omega⟩
 by_cases h4:b%4=1
 · obtain⟨k,hk⟩:=s b h4;exact⟨0,k,hm.trans (by simpa using hk)⟩
 · obtain⟨k,hk⟩:=s (-b) (by omega)
   exact⟨1,k,hm.trans (by
    rw[show b-(-1)^1*5^k = -(-b-5^k) by ring1];exact dvd_neg.mpr hk)⟩
private theorem p3_bZ {m a1 a2 b1 b2 : ℤ} (ha : m ∣ (a1 - a2)) (hb : m ∣ (b1 - b2)) :
 m ∣ (a1 * b1 - a2 * b2) :=
 (show a1*b1-a2*b2=(a1-a2)*b1+a2*(b1-b2) by ring1) ▸
  dvd_add (p3_K ha _) (p3_H hb _)
private theorem p3_b0 {m1 m2 x : ℤ} (hc : Int.gcd m1 m2 = 1) (h1 : m1 ∣ x) (h2 : m2 ∣ x) :
 m1 * m2 ∣ x := by
 obtain⟨k1,e1⟩:=h1;obtain⟨k2,e2⟩:=h2
 have aB:(1:ℤ)=m1*Int.gcdA m1 m2+m2*Int.gcdB m1 m2:=by simpa[hc] using Int.gcd_eq_gcd_ab m1 m2
 exact⟨k2*Int.gcdA m1 m2+k1*Int.gcdB m1 m2,by
  linear_combination x*aB+m1*Int.gcdA m1 m2*e2+m2*Int.gcdB m1 m2*e1⟩
private def p3_G (d b : ℤ) : Prop :=
 ∃ (j:ℕ) (w:ℤ),d∣((7:ℤ)^j*b-w)∧normalizedPeriod p3_e ((w:ℚ)/d)=0
private theorem p3_bG {d b1 b2} (h : d ∣ (b1 - b2)) : p3_G d b2 → p3_G d b1
 | ⟨j,w,hd,hp⟩=>⟨j,w,by simpa[mul_sub] using dvd_add (p3_H h ((7:ℤ)^j)) hd,hp⟩
private theorem p3_b1 {d b} {P c : ℕ} (ho : 1 ≤ P) (h7 : d ∣ ((7 : ℤ) ^ P - 1)) :
 p3_G d b → p3_G d ((7 : ℤ) ^ c * b)
 | ⟨j,w,hd,hp⟩=>⟨j+(P-1)*c,w,by
  have h1:d∣((7:ℤ)^(P*c)-1):=by rw[pow_mul];simpa using p3_au h7 c
  rw[show (7:ℤ)^(j+(P-1)*c)*((7:ℤ)^c*b)-w =
   (7:ℤ)^j*b*((7:ℤ)^(P*c)-1)+((7:ℤ)^j*b-w) by
   rw[show (7:ℤ)^(j+(P-1)*c)*((7:ℤ)^c*b) =
    (7:ℤ)^j*(7:ℤ)^((P-1+1)*c)*b by simp only[pow_add,add_mul,one_mul];ring,
    Nat.sub_add_cancel ho];ring1]
  exact dvd_add (p3_H h1 _) hd,hp⟩
private def p3_4 : List ℕ → Bool
 | []=>true
 | x :: xs=>(x+1).ble 2048&&p3_4 xs
private def p3_g : List ℕ → List ℕ → ℤ
 | g :: gs,k :: ks=>(g:ℤ)^k*p3_g gs ks
 | _,_=>1
private def p3_5 (m : ℕ) : List ℕ → List ℕ → ℕ
 | g :: gs,k :: ks=>p3_l 11 g m k*p3_5 m gs ks%m
 | _,_=>1%m
private theorem p3_bc (m : ℕ) : ∀ gs ks, p3_4 ks = true → ((p3_5 m gs ks : ℕ) : ℤ) = p3_g gs ks % m
 | [],_,_ | _ :: _,[],_=>by simp[p3_5,p3_g,Int.natCast_emod]
 | g :: gs,k :: ks,h=>by
  simp only[p3_4,p3_n,Nat.ble_eq] at h
  simp only[p3_5,p3_g,Int.natCast_emod,Nat.cast_mul,p3_Y g m k h.1,p3_bc m gs ks h.2,←Int.mul_emod]
private def p3_az (q : ℕ) : List ℕ → List ℕ → List ℕ
 | s :: ss,ks=>(ks.headD 0+s*q) :: p3_az q ss ks.tail
 | [],ks=>ks
private theorem p3_bH (q : ℕ) : ∀ gs ss ks, p3_g gs (p3_az q ss ks) = p3_g gs ks * p3_g gs ss ^ q
 | [],_,_ | _ :: _,[],_=>by simp[p3_az,p3_g]
 | g :: gs,s :: ss,ks=>by
  have:p3_g (g :: gs) ks=(g:ℤ)^ks.headD 0*p3_g gs ks.tail:=by cases ks <;> simp[p3_g]
  simp only[this,p3_az,p3_g,p3_bH q gs ss ks.tail,pow_add,mul_pow,pow_mul];ring1
private def p3_aM (m : ℕ) : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
 | [],[]=>true
 | g :: gs,(a,c,ss) :: rs=>(1:ℕ).ble a&&p3_4 (a :: c :: ss) &&
  (p3_l 11 g m a==p3_l 11 7 m c*p3_5 m gs ss%m)&&p3_aM m gs rs
 | _,_=>false
private def p3_bd : ℕ → List ℕ
 | 0=>[]
 | n+1=>n :: p3_bd n
private def p3_be : List ℕ → List (List ℕ)
 | []=>[[]]
 | a :: as=>(p3_bd a).flatMap fun r=>(p3_be as).map (r :: ·)
private def p3_aN (d : ℤ) (gs : List ℕ) : List (List ℕ) → List ℕ → Bool
 | [],[]=>true
 | rs :: rS,j :: js=>let m:=d.natAbs
  p3_4 (j :: rs)&&(p3_3 8 (p3_l 11 7 m j*p3_5 m gs rs%m:ℕ) d==((0,0),true)) && p3_aN d gs rS js
 | _,_=>false
private def p3_aA (d : ℤ) (o : ℕ) (gs : List ℕ) (rl : List (ℕ × ℕ × List ℕ)) (js : List ℕ) : Bool :=
 (d != 0)&&(1:ℕ).ble o&&(o+1).ble 2048&&(p3_l 11 7 d.natAbs o==1) &&
  p3_aM d.natAbs gs rl&&p3_aN d gs (p3_be (rl.map Prod.fst)) js
private theorem p3_bf {d b} (o : ℕ) (gs : List ℕ) (rl : List (ℕ × ℕ × List ℕ))
 (js ks : List ℕ) (cB : d ∣ (b - p3_g gs ks)) (h : p3_aA d o gs rl js = true) : p3_G d b := by
 refine p3_bG cB ?_;simp only[p3_aA,p3_n,p3_s,bne_iff_ne,Nat.ble_eq] at h
 rcases h with ⟨⟨⟨⟨⟨hd,ho⟩,oL⟩,o7⟩,rL⟩,hw⟩;have h7:=p3_bA d o hd oL o7
 have rN : ∀ a r,r<a → r∈p3_bd a:=fun a=>by
  induction a with
  | zero=>intro _ h;omega
  | succ a ih =>
   intro r h;exact (show r=a∨r<a by omega).elim
    (fun e=>e▸List.mem_cons_self) fun l=>List.mem_cons_of_mem a (ih r l)
 have wA : ∀ rS j1,p3_aN d gs rS j1=true→∀ rs∈rS,p3_G d (1*p3_g gs rs):=fun rS=>by
  induction rS with
  | nil=>intro _ _ _ h;cases h
  | cons r0 rS ih =>
   intro j1 h0 rs hm;rcases j1 with _ | ⟨j,j1⟩
   · cases h0
   · simp only[p3_aN,p3_4,p3_n,p3_s,Nat.ble_eq] at h0
     refine (List.mem_cons.mp hm).elim (fun e=>e▸?_) (ih j1 h0.2 rs);rw[one_mul]
     exact⟨j,(p3_l 11 7 d.natAbs j*p3_5 d.natAbs gs r0%d.natAbs:ℕ),Int.natAbs_dvd.mp (p3_w (by
       rw[Int.sub_emod,Int.natCast_emod,Nat.cast_mul,p3_Y 7 _ j h0.1.1.1,
        Nat.cast_ofNat,p3_bc _ gs r0 h0.1.1.2,←Int.mul_emod,Int.emod_emod,sub_self]
       rfl)),
      by simpa[p3_b,eisensteinToComplex] using p3_bD (z:=(0,0)) hd h0.1.2⟩
 have rD : ∀ gs1 rl,p3_aM d.natAbs gs1 rl=true→∀ (M:ℤ) ks1,
  (∀ rs∈p3_be (rl.map Prod.fst),p3_G d (M*p3_g gs1 rs)) →
  p3_G d (M*p3_g gs1 ks1):=fun gs1=>by
  induction gs1 with
  | nil=>intro rl hr M _ hb;rcases rl with _ | _ <;>
   [simpa[p3_g] using hb [] List.mem_cons_self;cases hr]
  | cons g gs1 ih =>
   intro rl hr M ks1 hb;cases rl with
   | nil=>cases hr
   | cons hd1 rl =>
   rcases hd1 with ⟨a,c,ss⟩;simp only[p3_aM,p3_4,p3_n,p3_s,Nat.ble_eq] at hr
   rcases hr with ⟨⟨⟨ha1,aL,cL,sL⟩,rM⟩,rR⟩;have hz:=congr_arg (Nat.cast (R:=ℤ)) rM
   rw[Int.natCast_emod,Nat.cast_mul,p3_Y g _ a aL,p3_Y 7 _ c cL,
    Nat.cast_ofNat,p3_bc _ gs1 ss sL,←Int.mul_emod] at hz
   let k:=ks1.headD 0;let kt:=ks1.tail
   rw[show p3_g (g :: gs1) ks1=(g:ℤ)^k*p3_g gs1 kt by cases ks1 <;> simp[k,kt,p3_g]]
   let q:=k/a;let r:=k%a
   have hq:=p3_au (x:=(g:ℤ)^a) (y:=(7:ℤ)^c*p3_g gs1 ss) (Int.natAbs_dvd.mp (p3_w
    (by rw[Int.sub_emod,hz,sub_self];rfl))) q
   rw[mul_pow,←pow_mul,←pow_mul] at hq
   refine p3_bG (b2:=(7:ℤ)^(c*q)*(M*g^r*p3_g gs1 (p3_az q ss kt)))
    (by
     rw[p3_bH,show M*((g:ℤ)^k*p3_g gs1 kt) -(7:ℤ)^(c*q)*(M*g^r*(p3_g gs1 kt*p3_g gs1 ss^q)) =
      M*g^r*p3_g gs1 kt*(g^(a*q)-7^(c*q)*p3_g gs1 ss^q) by
       conv_lhs=>rw[show k=a*q+r from (Nat.div_add_mod k a).symm,pow_add]
       ring]
     exact p3_H hq _)
    (p3_b1 ho h7 (ih rl rR _ _ fun rs hrs=>by
     rw[mul_assoc];exact hb (r :: rs) (List.mem_flatMap.mpr
      ⟨r,rN a r (Nat.mod_lt k ha1),List.mem_map.mpr ⟨rs,hrs,rfl⟩⟩)))
 simpa using rD gs rl rL 1 ks (wA _ js hw)
private def p3_B : List ℤ → List ℕ → ℤ
 | g :: gs,k :: ks=>g^k*p3_B gs ks
 | _,_=>1
private def p3_aB (m : ℤ) : List ℤ → List ℕ → Bool
 | [],[]=>true
 | g :: gs,G :: Gs=>((g-G)%m==0)&&p3_aB m gs Gs
 | _,_=>false
private theorem p3_bg (m : ℤ) : ∀ gs Gs ks, p3_aB m gs Gs = true → m ∣ (p3_B gs ks - p3_g Gs ks)
 | [],[],_,_ | _ :: _,_ :: _,[],_=>by simp[p3_B,p3_g]
 | _ :: _,[],_,h | [],_ :: _,_,h=>by cases h
 | g :: gs,G :: Gs,k :: ks,h=>by
  simp only[p3_aB,p3_n,p3_s] at h;exact p3_bZ (p3_au (p3_w h.1) k) (p3_bg m gs Gs ks h.2)
private def p3_al (d m1 m2 : ℤ) (g1 g2 : List ℤ) (Gs : List ℕ) : Bool :=
 (Int.gcd m1 m2==1)&&(m1*m2%d==0)&&p3_aB m1 g1 Gs&&p3_aB m2 g2 Gs
private theorem p3_aO {d m1 m2 b : ℤ} {g1 g2 : List ℤ} {Gs ks : List ℕ}
 (hr : p3_al d m1 m2 g1 g2 Gs = true) (h1 : m1 ∣ (b - p3_B g1 ks))
 (h2 : m2 ∣ (b - p3_B g2 ks)) : d ∣ (b - p3_g Gs ks) := by
 simp only[p3_al,p3_n,p3_s] at hr;rcases hr with ⟨⟨⟨hc,hd⟩,c1⟩,c2⟩
 exact (p3_w hd).trans (p3_b0 hc (by simpa using dvd_add h1 (p3_bg m1 g1 Gs ks c1))
  (by simpa using dvd_add h2 (p3_bg m2 g2 Gs ks c2)))
private def p3_aP (m : ℤ) (d : ℤ) : Bool := (m==1)||((m==2)&&(d%2==0))
private theorem p3_bI {m d b : ℤ} (h : p3_aP m d = true) (hb : Int.gcd b d = 1) : m ∣ (b - 1) := by
 simp only[p3_aP,Bool.or_eq_true,p3_n,p3_s] at h;rcases h with rfl | ⟨rfl,h2⟩;· exact one_dvd _
 have:=p3_bb h2 hb (by norm_num);omega
private theorem p3_aC (m : ℤ) (p g o : ℕ) (gs : List ℕ) (rl : List (ℕ × ℕ × List ℕ)) (js : List ℕ)
 {d b : ℤ} (hb : Int.gcd b d = 1)
 (h : (p3_aP m d && p3_ak p g d && p3_al d m p [1] [g] gs && p3_aA d o gs rl js) = true) :
 p3_G d b := by
 simp only[p3_n] at h;rcases h with ⟨⟨⟨hm,hp⟩,hc⟩,hl⟩;obtain⟨u,ha⟩:=p3_aL p g hp hb
 exact p3_bf o gs rl js [u] (p3_aO hc (by simpa[p3_B] using p3_bI hm hb)
  (by simpa[p3_B] using ha)) hl
private theorem p3_R (m : ℤ) (p1 g1 p2 g2 o : ℕ) (gs : List ℕ) (rl : List (ℕ × ℕ × List ℕ))
 (js : List ℕ) {d b : ℤ} (hb : Int.gcd b d = 1) (h : (p3_aP m d && p3_ak p1 g1 d && p3_ak p2 g2 d &&
  p3_al d m (p1 * p2) [1, 1] (gs.map Nat.cast) gs && p3_al (p1 * p2) p1 p2 [1, g1] [g2, 1] gs &&
  p3_aA d o gs rl js) = true) : p3_G d b := by
 simp only[p3_n] at h;rcases h with ⟨⟨⟨⟨⟨hm,h1⟩,h2⟩,c0⟩,c1⟩,hl⟩
 obtain⟨u,a1⟩:=p3_aL p1 g1 h1 hb;obtain⟨v,a2⟩:=p3_aL p2 g2 h2 hb
 have hp:((p1:ℤ)*p2)∣(b-p3_g gs [v,u]) :=
  p3_aO c1 (by simpa[p3_B] using a1) (by simpa[p3_B] using a2)
 have gP : ∀ (xs ks:List ℕ),p3_B (xs.map Nat.cast) ks=p3_g xs ks:=fun xs=>by
  induction xs with
  | nil=>simp[p3_B,p3_g]
  | cons x xs ih=>intro ks;cases ks <;> simp[p3_B,p3_g,ih]
 exact p3_bf o gs rl js [v,u] (p3_aO c0 (by simpa[p3_B] using p3_bI hm hb)
  (by rwa[gP])) hl
private theorem p3_aQ (m : ℤ) (p g o : ℕ) (gs : List ℕ) (rl : List (ℕ × ℕ × List ℕ)) (js : List ℕ)
 {d b : ℤ} (hb : Int.gcd b d = 1) (h : ((d % 2 == 0) && ((16 : ℤ) % m == 0) && p3_ak p g d &&
  p3_al d m p [1, 5, -1] [g, 1, 1] gs && p3_aA d o gs rl js) = true) : p3_G d b := by
 simp only[p3_n] at h;rcases h with ⟨⟨⟨hm,hp⟩,hc⟩,hl⟩
 obtain⟨u,v,a1⟩:=p3_bY m (by simp[hm]) hb;obtain⟨w,a2⟩:=p3_aL p g hp hb
 exact p3_bf o gs rl js [w,v,u] (p3_aO hc (by simpa[p3_B,mul_comm] using a1)
  (by simpa[p3_B] using a2)) hl
private theorem p3_b2N (t b : ℤ) (ht1 : -8 ≤ t) (ht2 : t ≤ -1)
 (hb : Int.gcd b (1 + 189 * t) = 1) : p3_G (1 + 189 * t) b := by
 interval_cases t
 · exact p3_aC 1 1511 11 755 [11] [(2,733,[])] [10,0] hb rfl
 · exact p3_aC 2 661 2 44 [663] [(15,27,[])] [11,13,31,29,32,6,43,19,30,37,2,42,38,33,0] hb rfl
 · exact p3_R 1 11 2 103 5 510 [1035,310] [(2,230,[0]),(1,153,[])] [83,0] hb rfl
 · exact p3_aQ 16 59 2 58 [769,709,591] [(2,42,[0,0]),(2,29,[1]),(2,0,[])] [18,1,7,24,18,10,16,0] hb
    rfl
 · exact p3_R 1 5 2 151 6 300 [6,152] [(1,103,[1]),(2,150,[])] [38,0] hb rfl
 · exact p3_aC 2 283 3 141 [3] [(2,70,[])] [0,0] hb rfl
 · exact p3_R 1 13 2 29 2 84 [118,262] [(4,12,[0]),(1,35,[])] [3,19,9,0] hb rfl
 · exact p3_aQ 4 47 5 46 [5,1,95] [(2,36,[0,0]),(1,0,[0]),(1,23,[])] [4,0] hb rfl
private theorem p3_b2P (t b : ℤ) (ht1 : 1 ≤ t) (ht2 : t ≤ 10)
 (hb : Int.gcd b (1 + 189 * t) = 1) : p3_G (1 + 189 * t) b := by
 interval_cases t
 · exact p3_R 2 5 2 19 2 12 [21,77] [(6,4,[0]),(1,9,[])] [8,9,9,10,0,0] hb rfl
 · exact p3_aC 1 379 2 378 [2] [(1,239,[])] [0] hb rfl
 · exact p3_aQ 8 71 7 70 [433,285,143] [(1,1,[0,1]),(2,0,[0]),(2,0,[])] [8,31,9,0] hb rfl
 · exact p3_aC 1 757 2 189 [2] [(4,61,[])] [22,0,0,0] hb rfl
 · exact p3_R 2 11 2 43 3 30 [89,431] [(7,17,[1]),(2,6,[])] [12,8,3,16,9,11,26,12,0,3,11,9,1,0] hb
    rfl
 · exact p3_R 1 5 2 227 2 452 [456,682] [(2,204,[0]),(1,113,[])] [16,0] hb rfl
 · exact p3_aQ 4 331 3 110 [665,1,663] [(3,53,[0,1]),(1,0,[0]),(2,0,[])] [14,0,0,40,55,0] hb rfl
 · exact p3_R 1 17 3 89 3 176 [715,802] [(1,113,[5]),(8,88,[])] [148,18,7,8,104,10,139,0] hb rfl
 · exact p3_R 2 23 5 37 2 198 [1519,741] [(4,44,[0]),(1,117,[])] [89,37,12,0] hb rfl
 · exact p3_R 1 31 3 61 2 60 [63,1770] [(1,49,[8]),(30,0,[])] [31,10,42,35,7,46,18,11,43,22,54,47,
    19,58,29,1,40,12,5,37,16,48,41,13,52,24,17,49,28,0] hb rfl

private theorem p3_b2 (t b : ℤ) (ht1 : -8 ≤ t) (ht2 : t ≤ 10) (ht0 : t ≠ 0)
 (hb : Int.gcd b (1 + 189 * t) = 1) : p3_G (1 + 189 * t) b :=
 (show t ≤ -1 ∨ 1 ≤ t by omega).elim (fun h => p3_b2N t b ht1 h hb) fun h => p3_b2P t b h ht2 hb

/-- Absolute minimal-`|d|` counterexample `gammaMinAbs = [[11152, 121], [-156681, -1700]]` in
`Gamma_1(189)` (with exact `16`-periodic orbit values) and sharp optimality: for every
`gamma in Gamma_1(189)` with `|d| < 1700` or `0 < d < 2080`, there exists `k in Z` with
`int_0^{gamma 0} f_psi(7^k * tau) dtau = 0`. -/
theorem heckeTheta7_gammaMinAbs_and_sharp_optimality :
    InGamma1 189 gammaMinAbs ∧
      (∀ k : ℤ, 0 ≤ k →
        normalizedPeriod heckeTheta7 (cuspRational gammaMinAbs * (7 : ℚ) ^ k) =
          eisensteinToComplex (orbitAbs16 k.toNat) * cmFundamentalPeriod) ∧
      (∀ k : ℤ, oldformCuspPeriod heckeTheta7 7 k (cuspRational gammaMinAbs) ≠ 0) ∧
      ∀ gamma : Matrix (Fin 2) (Fin 2) ℤ, InGamma1 189 gamma →
        (|gamma 1 1| < 1700 ∨ (0 < gamma 1 1 ∧ gamma 1 1 < 2080)) →
        ∃ k : ℤ, oldformCuspPeriod heckeTheta7 7 k (cuspRational gamma) = 0 := by
  obtain⟨h1,h2,h3⟩:=p3_bE gammaMinAbs 16 orbitAbs16 rfl fun m=>by
   unfold orbitAbs16;simp
  refine⟨h1,h2,h3,fun gamma hg bD=>?_⟩;let b:=gamma 0 1;let d:=gamma 1 1;obtain⟨t,ht⟩:=hg.2.2
  have dE:d=1+189*t:=by change d-1=189*t at ht;linarith
  have tR : -8≤t∧t≤10:=by
   rcases (show |d| < 1700∨0<d∧d<2080 from bD) with a | _
   · rw[abs_lt] at a;omega
   · omega
  by_cases h0:b=0∨t=0
  · refine⟨0,(p3_V 0 _).mpr ?_⟩;rcases h0 with e | e
    · simp only[cuspRational,show gamma 0 1=0 from e,Int.cast_zero,zero_div,zero_mul]
      exact p3_S p3_A 0
    · simp only[cuspRational,show gamma 1 1=1 by omega,Int.cast_one,div_one,zpow_zero,
       mul_one];exact p3_S p3_A b
  · obtain⟨hb0,ht0⟩:b≠0∧t≠0:=by omega
    obtain⟨b1,hb1,_⟩:=p3_ba hb0;have hdet:gamma 0 0*d-b*gamma 1 0=1:=hg.1.1
    obtain⟨j,w,cG,zW⟩:=p3_b2 t b1 tR.1 tR.2 ht0 (dE▸p3_aF
     (a:=gamma 0 0) (b:=7^b.natAbs.factorization 7*gamma 1 0)
     (by rw[hb1] at hdet;linarith))
    rw[←dE] at cG zW
    exact⟨j-(b.natAbs.factorization 7:ℤ),(p3_V _ _).mpr
     (by rw[p3_aj hb1];exact (p3_av (by omega) cG).trans zW)⟩

private theorem p4_uo : IsOpen UpperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
private theorem p4_q : (0 : ℝ) < 11 := by norm_num1
private theorem p4_M : (0 : ℝ) < 99 := by norm_num1
private theorem p4_6 : (0 : ℝ) < 1 / 2 := one_div_pos.mpr two_pos
private theorem p4_X : (0 : ℝ) < 1 / 22 := by norm_num1
private theorem p4_F : (11 : ℂ) ≠ 0 := Complex.ofReal_ofNat 11▸Complex.ofReal_ne_zero.mpr p4_q.ne'
open Real in
private theorem p4_aj : -2 * π < 0 := (neg_mul (2:ℝ) π).symm▸neg_lt_zero.mpr two_pi_pos
open Complex in
private theorem p4_a4 : 2 * (Real.pi : ℂ) * I ≠ 0 :=
 mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
private theorem p4_7 : Nat.Prime 11 :=
 Nat.prime_def_lt'.mpr ⟨by omega,fun m _ _ d=>by
  have:=Nat.mod_eq_zero_of_dvd d;rcases m with _|_|_|_|_|_|_|_|_|_|_|_<;>omega⟩
private theorem p4_C {z : ℂ} (h : 0 < z.im) : z ≠ 0 := fun e=>h.ne' (e▸Complex.zero_im)
open Complex in
private theorem p4_as (z : ℂ) : ((11 : ℂ) * z).im = 11 * z.im := by
 rw[mul_im,re_ofNat,im_ofNat,zero_mul,add_zero]
private theorem p4_S {z : ℂ} (h : 0 < z.im) : 0 < ((11 : ℂ) * z).im := (p4_as z).symm▸mul_pos p4_q h
open Complex in
private theorem p4_bI (q : ℕ) (z : ℂ) : ((q : ℂ) * z).im = q * z.im := by
 rw[mul_im,natCast_re,natCast_im,zero_mul,add_zero]
private theorem p4_aM {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : 0 < z.im) : 0 < ((q : ℂ) * z).im :=
 (p4_bI q z).symm▸mul_pos (Nat.cast_pos.mpr hq) hz
open Complex in
private theorem p4_x (y : ℝ) : ((y : ℂ) * I).im = y := by
 rw[mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,zero_mul,add_zero]
private theorem p4_8 {y : ℝ} (h : 0 < y) : 0 < ((y : ℂ) * Complex.I).im := (p4_x y).symm▸h
open Complex in
private theorem p4_at (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by
 rw[add_im,ofReal_im,zero_add,p4_x]
open Complex in
private theorem p4_au (r : ℚ) (y : ℝ) : ((r : ℂ) + (y : ℂ) * I).im = y := by
 rw[add_im,ratCast_im,zero_add,p4_x]
private theorem p4_T (z : ℂ) (k : ℤ) : (z + (k : ℂ)).im = z.im := by
 rw[Complex.add_im,Complex.intCast_im,add_zero]
private theorem p4_ak (z : ℂ) : (z / 11).im = z.im / 11 := by
 rw[←Complex.ofReal_ofNat,Complex.div_ofReal_im]
private theorem p4_a5 (z : ℂ) (q : ℕ) : (z / (q : ℂ)).im = z.im / q := by
 rw[←Complex.ofReal_natCast,Complex.div_ofReal_im]
open Complex in
private theorem p4_aN {z : ℂ} (h : 0 < z.im) : 0 < (-1 / z).im := by
 rw[neg_div,one_div,neg_im,inv_im,neg_div,neg_neg];exact div_pos h (normSq_pos.mpr (p4_C h))
open Complex Real in
private noncomputable def p4_m (z : ℂ) : ℂ := cexp (2*π*I*z)
open Real in
private noncomputable def p4_a (x : ℝ) : ℝ := rexp (-2*π*x)
open Complex Real in
private theorem p4_Y (z : ℂ) : ‖p4_m z‖ = p4_a z.im := by
 rw[p4_m,p4_a,norm_exp];congr 1
 simp only[mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,re_ofNat,im_ofNat];ring1
open Complex Real in
private theorem p4_9 (n : ℕ) (z : ℂ) : cexp (2 * π * I * n * z) = p4_m z ^ n := by
 rw[p4_m,←Complex.exp_nat_mul];exact congrArg cexp (by ring1)
open Real in
private theorem p4_aO {x : ℝ} (h : 0 < x) : p4_a x < 1 :=
 exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos p4_aj h)
private theorem p4_aP {z : ℂ} (h : 0 < z.im) : ‖p4_m z‖ < 1 := (p4_Y z).trans_lt (p4_aO h)
open Real in
private theorem p4_av {x y} (h : x ≤ y) : p4_a y ≤ p4_a x :=
 exp_le_exp.mpr (mul_le_mul_of_nonpos_left h p4_aj.le)
private theorem p4_ae (u : ℂ) : u ^ (-2 : ℤ) = (u ^ 2)⁻¹ := by
 rw[zpow_neg,show(2:ℤ)=(2:ℕ) from rfl,zpow_natCast]
private theorem p4_U {u : ℂ} (h : u ≠ 0) : u ^ (-2 : ℤ) * u ^ 2 = 1 := by
 rw[p4_ae,inv_mul_cancel₀ (pow_ne_zero 2 h)]
open Real Filter in
private theorem p4_aw (C : ℝ) : Tendsto (fun y : ℝ => C * rexp (-2 * π * y)) atTop (nhds 0) := by
 have h:=(tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg p4_aj)).const_mul C
 rwa[mul_zero]at h
open Complex Real in
private theorem p4_a6 {a b : ℂ} (k : ℤ) (h : a = b + k * (2 * π * I)) : cexp a = cexp b := by
 rw[h,Complex.exp_add,Complex.exp_int_mul,exp_two_pi_mul_I,one_zpow,mul_one]
open Complex Metric in
private theorem p4_bJ {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖log (1 - z)‖ ≤ 2 * ‖z‖ := by
 have h:∀w∈closedBall (0:ℂ) (1/2),HasDerivAt (fun u=>log (1-u)) (-(1-w)⁻¹) w∧
   ‖-(1-w)⁻¹‖≤2:=fun w a=>by
  rw[mem_closedBall_zero_iff]at a;have p:(1/2:ℝ)≤(1-w).re:=by
   have:=(abs_le.mp (abs_re_le_norm w)).2;rw[sub_re,one_re];linarith
  refine⟨by
   have r:=(by norm_num1:(0:ℝ)<1/2).trans_le p;have q:1-w≠0:=fun e=>r.ne' (e▸zero_re)
   simpa only[Function.comp_def,id,exp_log q,zero_sub,one_div,mul_neg,mul_one] using
    (HasDerivAt.of_local_left_inverse
    (continuousAt_clog (mem_slitPlane_iff.mpr (Or.inl r))) (hasDerivAt_exp _) (exp_ne_zero _)
    (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds r)
     fun u g=>exp_log fun e=>g.ne' (e▸zero_re))).comp w
    ((hasDerivAt_const w 1).sub (hasDerivAt_id w)),?_⟩
  rw[norm_neg,norm_inv]
  exact(inv_anti₀ (by norm_num1) (p.trans ((le_abs_self _).trans (abs_re_le_norm _)))).trans_eq
   (by norm_num1)
 simpa only[sub_zero,log_one] using Convex.norm_image_sub_le_of_norm_deriv_le
  (fun w m=>(h w m).1.differentiableAt) (fun w m=>(h w m).1.deriv.symm▸(h w m).2)
  (convex_closedBall (0:ℂ) (1/2)) (mem_closedBall_self (by norm_num1))
  (by rwa[mem_closedBall_zero_iff])
open Complex Finset in
private theorem p4_aa {q : ℂ} (a : ‖q‖ < 1) :
  Multipliable (fun n => 1 - q ^ (n + 1)) ∧ (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 :=
 have d:∀n,1-q^(n+1)≠0:=fun n e=>
  (pow_lt_one₀ (norm_nonneg q) a n.succ_ne_zero).ne (by rw[←norm_pow,(sub_eq_zero.mp
   e).symm,norm_one])
 let ⟨M,f⟩:=exists_pow_lt_of_lt_one (by norm_num1:(0:ℝ)<1/2) a
 by
 have c:Summable (fun n=>log (1-q^(n+1))):=(summable_nat_add_iff M).mp
  (Summable.of_norm_bounded (((summable_nat_add_iff (M+1)).mpr
   (summable_geometric_of_lt_one (norm_nonneg q) a)).mul_left 2) fun n=>by
   refine(p4_bJ ?_).trans_eq (congrArg (2* ·) (norm_pow q _))
   rw[norm_pow];exact(pow_le_pow_of_le_one (norm_nonneg q) a.le (by omega)).trans f.le)
 have b:HasProd (fun n=>1-q^(n+1)) (cexp (∑' n:ℕ,log (1-q^(n+1)))):=
  (c.hasSum.cexp.congr_fun fun n=>(exp_log (d n)).symm)
 exact⟨b.multipliable,b.tprod_eq▸exp_ne_zero _⟩
private theorem p4_Z (m : ℤ) : 0 ≤ m * (3 * m - 1) ∧
  2 * (m * (3 * m - 1) / 2) = m * (3 * m - 1) ∧ 2 * m ^ 2 ≤ m * (3 * m - 1) :=
 have g:∀k:ℤ,1≤k→0≤m*(k*m-1):=fun k a=>
  (lt_or_ge m 0).elim (fun h=>mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.mpr
   ((mul_nonpos_of_nonneg_of_nonpos (by omega) h.le).trans zero_le_one)))
   fun h=>(eq_or_lt_of_le h).elim (fun e=>by rw[←e,zero_mul]) fun p=>
    Int.mul_nonneg p.le (by have:=Int.mul_le_mul a p (by omega) (by omega);omega)
 ⟨g 3 (by omega),Int.mul_ediv_cancel' (m.even_or_odd.elim
  (fun⟨c,e⟩=>⟨c*(6*c-1),by rw[e];ring1⟩)
  fun⟨c,e⟩=>⟨(2*c+1)*(3*c+1),by rw[e];ring1⟩),
  sub_nonneg.mp ((show m*(3*m-1)-2*m^2=m*(1*m-1)by ring1)▸g 1 le_rfl)⟩
private theorem p4_ax (x : ℤ) : (-1 : ℂ) ^ x.natAbs = (-1 : ℂ) ^ x := by
 set n:=x.natAbs
 rcases x.natAbs_eq with h | h
 · rw[h,zpow_natCast]
 · rw[h,zpow_neg,zpow_natCast,←inv_pow,inv_neg,inv_one]
private theorem p4_ay (m : ℤ) : m.natAbs ≤ (m * (3 * m - 1) / 2).toNat :=
 have h1:(m.natAbs:ℤ)≤m^2:=by
  rw[←Int.natAbs_sq,sq,←Nat.cast_mul];exact Nat.cast_le.mpr (Nat.le_mul_self m.natAbs)
 have:=(p4_Z m).2.2
 by omega
private noncomputable def p4_n (q : ℂ) (k m : ℕ) : ℂ := ∏j∈Finset.range m,(1-q^(k+j))
private def p4_r (k : ℕ) : ℕ := k*(3*k-1)/2
private def p4_h (k : ℕ) : ℕ := k*(3*k+1)/2
private noncomputable def p4_0 (q : ℂ) (k : ℕ) : ℂ := ∑' m:ℕ,q^(p4_h k+k*m)*p4_n q k (m+1)
private theorem p4_a7 (q : ℂ) (k m : ℕ) : p4_n q k (m + 1) = (1 - q ^ k) * p4_n q (k + 1) m := by
 rw[p4_n,Finset.prod_range_succ',add_zero,mul_comm]
 exact congrArg (_* ·) (Finset.prod_congr rfl fun j _=>by rw[add_assoc,add_comm 1 j])
private theorem p4_al (k : ℕ) :
  2 * p4_r (k + 1) = (k + 1) * (3 * k + 2) ∧ 2 * p4_h k = k * (3 * k + 1) :=
 ⟨by
  rw[p4_r,show 3*(k+1)-1=3*k+2 by omega]
  exact Nat.mul_div_cancel' (k.even_or_odd.elim (fun⟨c,e⟩=>⟨(2*c+1)*(3*c+1),by rw[e];ring1⟩)
   fun⟨c,e⟩=>⟨(c+1)*(6*c+5),by rw[e];ring1⟩),
  Nat.mul_div_cancel' (k.even_or_odd.elim (fun⟨c,e⟩=>⟨c*(6*c+1),by rw[e];ring1⟩)
   fun⟨c,e⟩=>⟨(2*c+1)*(3*c+2),by rw[e];ring1⟩)⟩
open Real Finset in
private theorem p4_am {q : ℂ} (b : ‖q‖ < 1) (c k d : ℕ) :
  (∀ m, ‖q ^ (d + (k + 1) * m) * p4_n q (c + 1) m‖ ≤
    rexp (1 - ‖q‖)⁻¹ * ‖q‖ ^ d * (‖q‖ ^ (k + 1)) ^ m) ∧
  Summable (fun m => q ^ (d + (k + 1) * m) * p4_n q (c + 1) m) :=
 have a:=norm_nonneg q
 have h:=summable_geometric_of_lt_one a b
 have f:∀m,‖q^(d+(k+1)*m)*p4_n q (c+1) m‖≤rexp (1-‖q‖)⁻¹ * ‖q‖^d*(‖q‖^(k+1))^m:=fun m=>by
  have g:‖p4_n q (c+1) m‖≤rexp (1-‖q‖)⁻¹ :=
   ((Complex.norm_prod _ _).trans_le (by induction m with | zero => rfl | succ j u =>
    rw[prod_range_succ,prod_range_succ];refine mul_le_mul u ((norm_sub_le 1 _).trans ?_) (by
     positivity) (by positivity);rw[norm_one,norm_pow,add_comm];exact add_one_le_exp _)).trans
    ((exp_sum _ _).symm.trans_le (exp_le_exp.mpr ((show ∑j∈range m,‖q‖^(c+1+j)=
     ∑i∈(range m).image (c+1+ ·),‖q‖^i from
      (sum_image fun _ _ _ _ e=>add_left_cancel e).symm).trans_le
     ((h.sum_le_tsum _ fun _ _=>pow_nonneg a _).trans (tsum_geometric_of_lt_one a b).le))))
  rw[norm_mul,norm_pow,pow_add,pow_mul,mul_comm _ ‖p4_n q _ m‖,mul_assoc]
  exact mul_le_mul_of_nonneg_right g (mul_nonneg (pow_nonneg a _) (pow_nonneg (pow_nonneg a _) _))
 ⟨f,Summable.of_norm_bounded ((summable_geometric_of_lt_one (pow_nonneg a _)
  (pow_lt_one₀ a b k.succ_ne_zero)).mul_left _) f⟩
private theorem p4_bK {q : ℂ} (b : ‖q‖ < 1) (k : ℕ) :
  p4_0 q (k + 1) = q ^ p4_h (k + 1) - q ^ p4_r (k + 2) - p4_0 q (k + 2) :=
 let j:=k+1
 have a:=(p4_am b j k (p4_h j)).2
 have c:=(p4_am b j k (p4_h j+j)).2
 have f:=(p4_am b j j (p4_r (j+1))).2
 have p:=(p4_al j).2
 have d:=(p4_al j).1
 have o:=(p4_al (j+1)).2
 have n:p4_h j+j+j+1=p4_r (j+1):=Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1)
  (by rw[Nat.mul_add,Nat.mul_add,Nat.mul_add,p,d];ring1)
 have l:p4_r (j+1)+(j+1)=p4_h (j+1):=Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1)
  (by rw[Nat.mul_add,d,o];ring1)
 have e:Summable fun m=>q^(p4_h j+j*(m+1))*p4_n q (j+1) (m+1):=a.comp_injective Nat.succ_injective
 have i:p4_0 q j=(∑' m,q^(p4_h j+j*m)*p4_n q (j+1) m) - ∑' m,q^(p4_h j+j+j*m)*p4_n q (j+1) m:=by
  rw[←a.tsum_sub c];exact tsum_congr fun m=>by
   rw[p4_a7,show p4_h j+j+j*m=p4_h j+j*m+j by ring1,pow_add];ring1
 by
 have h:(∑' m,(q^(p4_h j+j*(m+1))*p4_n q (j+1) (m+1) - q^(p4_h j+j+j*m)*p4_n q (j+1) m))=
   -(∑' m,q^(p4_r (j+1)+(j+1)*m)*p4_n q (j+1) m):=by
  rw[←tsum_neg];exact tsum_congr fun m=>by
   rw[show p4_n q (j+1) (m+1)=p4_n q (j+1) m*(1-q^(j+1+m)) from Finset.prod_range_succ _ _,
    show p4_h j+j*(m+1)=p4_h j+j+j*m by ring1,
    show p4_r (j+1)+(j+1)*m=p4_h j+j+j*m+(j+1+m)by rw[←n];ring1,pow_add];ring1
 have g:(∑' m,q^(p4_r (j+1)+(j+1)*(m+1))*p4_n q (j+1) (m+1))=p4_0 q (j+1):=
  tsum_congr fun m=>by rw[show p4_r (j+1)+(j+1)*(m+1)=
   p4_h (j+1)+(j+1)*m by rw[←l];ring1]
 rw[i,a.tsum_eq_zero_add,mul_zero,add_zero,show p4_n q (j+1) 0=1 from rfl,mul_one,add_sub_assoc,
  ←e.tsum_sub c,h,f.tsum_eq_zero_add,mul_zero,add_zero,
  show p4_n q (j+1) 0=1 from rfl,mul_one,g];ring1
open Real Filter in
private theorem p4_bL {q : ℂ} (b : ‖q‖ < 1) : Tendsto
  (fun K => (-1 : ℂ) ^ (K + 1) * (q ^ p4_r (K + 1) + p4_0 q (K + 1))) atTop (nhds 0) :=
 have a:=norm_nonneg q
 have e:=sub_pos.mpr b
 let B:=rexp (1-‖q‖)⁻¹
 by
 refine squeeze_zero_norm (fun K=>show _≤(1+2*B*(1-‖q‖)⁻¹)*‖q‖^(K+1)by
  set k:=K+1;have d:=pow_lt_one₀ a b K.succ_ne_zero
  have h:k≤p4_r k:=(Nat.le_div_iff_mul_le zero_lt_two).mpr (Nat.mul_comm k 2▸Nat.mul_le_mul_left k
   (show 2≤3*(K+1)-1 by omega))
  have g:k≤p4_h k:=(Nat.le_div_iff_mul_le zero_lt_two).mpr (Nat.mul_comm k 2▸Nat.mul_le_mul_left k
   (show 2≤3*k+1 by omega))
  have j:=p4_am b k K (p4_h k)
  have c:=(summable_geometric_of_lt_one (pow_nonneg a k) d).mul_left (2*(B*‖q‖^p4_h k))
  have le:∀m,‖q^(p4_h k+k*m)*p4_n q k (m+1)‖≤2*(B*‖q‖^p4_h k)*(‖q‖^k)^m:=fun m=>by
   rw[p4_a7,mul_left_comm,norm_mul,mul_assoc]
   exact mul_le_mul ((norm_sub_le 1 _).trans (by
     rw[norm_one,norm_pow];exact((add_le_add_right (pow_le_one₀ a b.le) 1).trans_eq
      one_add_one_eq_two)))
    (j.1 m) (norm_nonneg _) two_pos.le
  have i:‖p4_0 q k‖≤2*B*(1-‖q‖)⁻¹ * ‖q‖^k:=by
   refine(norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) le c)).trans
    ((Summable.tsum_le_tsum le (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) le c) c).trans ?_)
   rw[tsum_mul_left,tsum_geometric_of_lt_one (pow_nonneg a k) d,
    show 2*(B*‖q‖^p4_h k)*(1-‖q‖^k)⁻¹ = 2*B*(1-‖q‖^k)⁻¹ * ‖q‖^p4_h k by ring1]
   have f:0≤2*B:=mul_nonneg two_pos.le (exp_nonneg _)
   exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ e (sub_le_sub_left (pow_le_of_le_one a
    b.le K.succ_ne_zero) 1)) f)
    (pow_le_pow_of_le_one a b.le g) (pow_nonneg a _) (mul_nonneg f (inv_nonneg.mpr e.le))
  rw[norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,add_mul,one_mul]
  exact(norm_add_le _ _).trans (add_le_add (by rw[norm_pow];exact pow_le_pow_of_le_one a b.le h) i))
  (by
   have t:=((tendsto_pow_atTop_nhds_zero_of_lt_one a b).comp
    (tendsto_add_atTop_nat 1)).const_mul (1+2*B*(1-‖q‖)⁻¹)
   rwa[mul_zero]at t)
open Filter Finset in
private theorem p4_a8 {q : ℂ} (a : ‖q‖ < 1) : ∏' n : ℕ, (1 - q ^ (n + 1)) =
  ∑' m : ℤ, (-1 : ℂ) ^ m.natAbs * q ^ (m * (3 * m - 1) / 2).toNat :=
 have e:=norm_nonneg q
 have r:=summable_geometric_of_lt_one e a
 have d:Summable fun i:ℕ=>q^(i+1)* ∏j∈Iio i,(1-q^(j+1)):=((p4_am a 0 0 1).2).congr fun i=>by
   simp only[p4_n,Nat.Iio_eq_range,zero_add,one_mul,add_comm 1 i]
   exact congrArg (_* ·) (prod_congr rfl fun _ _=>by rw[add_comm 1])
 have u:∏' n:ℕ,(1-q^(n+1))=1-q-p4_0 q 1:=by
  rw[tprod_one_sub_ordered d (p4_aa a).1,d.tsum_eq_zero_add]
  simp only[zero_add,pow_one,Nat.Iio_eq_range,range_zero,prod_empty,mul_one,sub_sub]
  refine congrArg (1 - ·) (congrArg (q+ ·) (tsum_congr fun m=> ?_))
  rw[show m+1+1=p4_h 1+1*m by change _=2+1*m;omega]
  exact congrArg (_* ·) (prod_congr rfl fun _ _=>by rw[add_comm 1])
 by
 have o:∀K,∏' n:ℕ,(1-q^(n+1))=1+(∑j∈range K,(-1:ℂ)^(j+1)*(q^p4_r (j+1)+q^p4_h (j+1)))+
   (-1:ℂ)^(K+1)*(q^p4_r (K+1)+p4_0 q (K+1)):=fun K=>by
  induction K with
  | zero=>rw[range_zero,sum_empty,add_zero,zero_add,pow_one,show p4_r 1=1 from rfl,pow_one,u];ring1
  | succ K ih=>rw[ih,sum_range_succ,p4_bK a K,pow_succ (-1:ℂ)];ring1
 let b (m:ℤ):ℂ:=(-1:ℂ)^m.natAbs*q^(m*(3*m-1)/2).toNat
 have c:∀f:ℕ→ℤ,(∀j,j≤(f j).natAbs)→Summable fun j=>b (f j):=fun f p=>
  Summable.of_norm_bounded r fun j=>by
   simp only[b,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
   exact pow_le_pow_of_le_one e a.le ((p j).trans (p4_ay _))
 have l:=c (fun j=>j+1) fun _=>by omega
 have k:=c (fun j=> -(j+1:ℤ)) fun _=>by omega
 have hs:=(l.hasSum.add k.hasSum).congr_fun fun j=>show(-1:ℂ)^(j+1)*(q^p4_r (j+1)+q^p4_h (j+1))=
   b (j+1)+b (-(j+1:ℤ))by
  rcases p4_al j with⟨t,_⟩;have s:=(p4_al (j+1)).2
  have p1:=(p4_Z (j+1)).2.1;have p2:=(p4_Z (-(j+1:ℤ))).2.1
  have q1:(2:ℤ)*p4_r (j+1)=(j+1)*(3*(j+1)-1):=by
   have h:((2*p4_r (j+1):ℕ):ℤ)=(((j+1)*(3*j+2):ℕ):ℤ):=congrArg Nat.cast t;push_cast at h
   exact h.trans (by ring1)
  have q2:(2:ℤ)*p4_h (j+1)=(-(j+1:ℤ))*(3*-(j+1:ℤ)-1):=by
   have h:((2*p4_h (j+1):ℕ):ℤ)=(((j+1)*(3*(j+1)+1):ℕ):ℤ):=congrArg Nat.cast s;push_cast at h
   exact h.trans (by ring1)
  dsimp only[b];rw[show((j:ℤ)+1).natAbs=j+1 by omega,show(-(j+1:ℤ)).natAbs=j+1 by omega,
   show(((j:ℤ)+1)*(3*(j+1)-1)/2).toNat=p4_r (j+1)by omega,
   show((-(j+1:ℤ))*(3*-(j+1:ℤ)-1)/2).toNat=p4_h (j+1)by omega,mul_add]
 rw[tsum_of_add_one_of_neg_add_one l k,add_assoc,add_left_comm,show b 0=1 from one_mul 1]
 have g:=tendsto_const_nhds (x:=∏' n:ℕ,(1-q^(n+1))).sub (p4_bL a)
 rw[sub_zero]at g
 exact tendsto_nhds_unique (g.congr fun K=>by rw[o K];ring1)
  (tendsto_const_nhds.add hs.tendsto_sum_nat)
private theorem p4_J (z : ℂ) :
  (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (n + 1 : ℕ) * z))) =
  ∏' n : ℕ, (1 - p4_m z ^ (n + 1)) := tprod_congr fun n=>congrArg (1 - ·) (p4_9 (n+1) z)
open Complex in
private theorem p4_aQ {z : ℂ} (a : 0 < z.im) :
  dedekindEta z = cexp (Real.pi * I * z / 12) * jacobiTheta₂ ((1 - z) / 2) (3 * z) := by
 rw[dedekindEta,jacobiTheta₂,p4_J,p4_a8 (p4_aP a)];congr 1;refine tsum_congr fun m=> ?_
 rcases p4_Z m with⟨b,h2,_⟩
 rw[jacobiTheta₂_term,p4_ax,←exp_pi_mul_I,←exp_int_mul,p4_m,←exp_nat_mul,←exp_add]
 have c:(2:ℤ)*((m*(3*m-1)/2).toNat:ℤ)=m*(3*m-1):=by
  rwa[Int.toNat_of_nonneg (Int.ediv_nonneg b (by norm_num1))]
 have e:(2:ℂ)*(m*(3*m-1)/2).toNat=(m:ℂ)*(3*m-1):=by
  have:=congrArg (Int.cast (R:=ℂ)) c
  simpa only[Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_one,Int.cast_natCast] using this
 exact congrArg cexp (by linear_combination (Real.pi:ℂ)*I*z*e)
private theorem p4_az {z : ℂ} (a : 0 < z.im) : dedekindEta z ≠ 0 := by
 rw[dedekindEta,p4_J];exact mul_ne_zero (Complex.exp_ne_zero _) (p4_aa (p4_aP a)).2
open Complex in
private theorem p4_aR : DifferentiableOn ℂ dedekindEta UpperHalfPlaneSet :=
 DifferentiableOn.congr (fun z (hz:0<z.im)=>
  ((((differentiableAt_id.const_mul _).div_const _).cexp).mul
   ((hasFDerivAt_jacobiTheta₂ ((1-z)/2) (show 0<((3:ℂ)*z).im by
    rw[mul_im,re_ofNat,im_ofNat,zero_mul,add_zero]
    exact mul_pos three_pos hz)).differentiableAt.comp z
    ((((differentiableAt_const (1:ℂ)).sub differentiableAt_id).div_const 2).prodMk
     (differentiableAt_id.const_mul 3)))).differentiableWithinAt) fun _ h=>p4_aQ h
open Complex Real in
private theorem p4_bM (z : ℂ) : dedekindEta (z + 1) = cexp (π * I / 12) * dedekindEta z := by
 rw[dedekindEta,dedekindEta,p4_J,p4_J,show p4_m (z+1)=p4_m z by
  rw[p4_m,p4_m,mul_add,Complex.exp_add,mul_one,exp_two_pi_mul_I,mul_one],
  ←mul_assoc,←Complex.exp_add]
 exact congrArg (· * _) (congrArg cexp (by ring1))
open Complex Real in
private theorem p4_bN {u : ℂ} (c : 0 < u.im) : jacobiTheta₂ ((-u - 1) / 6) (u / 3) =
   (1 + cexp (-π * I / 3)) * jacobiTheta₂ ((1 - u) / 2) (3 * u) :=
 let f (n:ℤ):ℂ:=jacobiTheta₂_term n ((-u-1)/6) (u/3)
 have b:0<(u/3).im:=by
  rw[←ofReal_ofNat,div_ofReal_im];exact div_pos c three_pos
 have a:=(hasSum_jacobiTheta₂_term ((-u-1)/6) b).summable
 by
 let e:Fin 3×ℤ ≃ ℤ:=⟨fun p=>3*p.2+p.1.1,fun n=>(⟨(n%3).toNat,by
   have:=Int.emod_lt_of_pos n (by norm_num1:(0:ℤ)<3)
   have:=Int.emod_nonneg n (by norm_num1:(3:ℤ)≠0);omega⟩,n/3),
  fun⟨r,_⟩=>Prod.ext (Fin.ext (by dsimp only;have:=r.2;omega)) (by dsimp only;have:=r.2;omega),
  fun n=>by
   dsimp only;have:=Int.emod_nonneg n (by norm_num1:(3:ℤ)≠0)
   have:=Int.mul_ediv_add_emod n 3;omega⟩
 set w:=cexp (-π*I/3)
 set T:=jacobiTheta₂ ((1-u)/2) (3*u)
 have j:(∑' m:ℤ,f (3*m))=T:=tsum_congr fun m=>p4_a6 (-m) (by push_cast;ring1)
 have i:(∑' m:ℤ,f (3*m+1))=w*T:=by
  dsimp only[T];rw[jacobiTheta₂,← (Equiv.neg ℤ).tsum_eq,←tsum_mul_left];exact tsum_congr fun m=>by
   simp only[f,w,jacobiTheta₂_term,Equiv.neg_apply,←Complex.exp_add];push_cast
   exact congrArg cexp (by ring1)
 let v:ℤ ≃ ℤ:=⟨fun m=> -m-1,fun m=> -m-1,fun _=>by ring1,fun _=>by ring1⟩
 have hs:(∑' m:ℤ,f (3*m+2))=-(∑' m:ℤ,f (3*m+2)):=
  ((v.tsum_eq fun m=>f (3*m+2)).symm.trans (tsum_congr fun m=>by
   simp only[f,v,jacobiTheta₂_term,Equiv.coe_fn_mk,←neg_one_mul (cexp _),←exp_pi_mul_I,
    ← Complex.exp_add]
   exact p4_a6 m (by
    push_cast;ring1))).trans tsum_neg
 have g:(∑' m:ℤ,f (3*m+2))=0:=(mul_eq_zero.mp (show(2:ℂ)* ∑' m,f (3*m+2)=0 by
   linear_combination hs)).resolve_left two_ne_zero
 have d:Summable (f∘e):=a.comp_injective e.injective
 rw[jacobiTheta₂,show(∑' n,f n)=∑' p,(f∘e) p from(e.tsum_eq f).symm,
  d.tsum_prod' fun r=>a.comp_injective fun _ _ h=>
   congrArg Prod.snd (e.injective (h:e (r,_)=e (r,_))),
  tsum_fintype,Fin.sum_univ_three]
 change(∑' m,f (3*m+(0:ℕ)))+(∑' m,f (3*m+(1:ℕ)))+(∑' m,f (3*m+(2:ℕ)))=_
 simp only[Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero,j,i,g];ring1
open Complex Real in
private theorem p4_aS {z : ℂ} (c : 0 < z.im) :
  dedekindEta (-1 / z) ^ 2 = -I * z * dedekindEta z ^ 2 :=
 have b:=p4_C c
 let u:=-1/z
 have f:=p4_aN c
 have e:u*z=-1:=div_mul_cancel₀ (-1:ℂ) b
 have g:=jacobiTheta₂_functional_equation ((1-z)/2) (3*z)
 have n:(6:ℂ)≠0:=by
  rw[(by norm_num1:(6:ℂ)=2*3)];exact mul_ne_zero two_ne_zero three_ne_zero
 by
 rw[show(1-z)/2/(3*z)=(-u-1)/6 by
  rw[div_div,div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero three_ne_zero b)) n]
  linear_combination 6*e,show -1/(3*z)=u/3 by rw[div_mul_eq_div_div,div_right_comm]]at g
 set w:=cexp (-π*I/3)
 have j:w^3=-1:=by
  rw[←Complex.exp_nat_mul,show((3:ℕ):ℂ)*(-π*I/3)=-(π*I)by
   rw[Nat.cast_ofNat];ring1,Complex.exp_neg,exp_pi_mul_I,inv_neg,inv_one]
 have i:(1+w)^2=3*w:=mul_left_cancel₀ (a:=w+1) (fun h=>by
  have d:=congrArg im h;rw[add_im,one_im,add_zero,show w=cexp (((-(π/3):ℝ):ℂ)*I)by
   dsimp only[w];rw[ofReal_neg,ofReal_div,ofReal_ofNat]
   exact congrArg cexp (by ring1),exp_mul_I]at d
  simp only[add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,add_zero,zero_add,zero_im,
   ←ofReal_sin,←ofReal_cos,Real.sin_neg,Real.sin_pi_div_three]at d
  exact(neg_lt_zero.mpr (div_pos (Real.sqrt_pos.mpr three_pos) two_pos)).ne d)
  (by linear_combination j)
 set s:=(-I*(3*z))^(1/2:ℂ)
 have k:s^2=-I*(3*z):=by
  simpa only[s,one_div,Nat.cast_ofNat] using cpow_nat_inv_pow (-I*(3*z)) two_ne_zero
 have l:w*(cexp (π*I*z/12)*cexp (-π*I*((1-z)/2)^2/(3*z)))^2=cexp (π*I*u/12)^2:=by
  simp only[w,←Complex.exp_nat_mul,←Complex.exp_add,Nat.cast_ofNat]
  refine congrArg cexp (mul_right_cancel₀ b ?_)
  have t :-(π:ℂ)*I*((1-z)/2)^2/(3*z)*z=-π*I*((1-z)/2)^2/3:=by
   rw[div_eq_mul_inv,mul_inv (3:ℂ) z,show -(π:ℂ)*I*((1-z)/2)^2*((3:ℂ)⁻¹ * z⁻¹)*z=
     -π*I*((1-z)/2)^2*(3:ℂ)⁻¹ * (z⁻¹ * z)by ring1,
    inv_mul_cancel₀ b,mul_one,←div_eq_mul_inv]
  linear_combination 2*t-(π*I/6)*e
 have m:dedekindEta z^2=3*(s^2)⁻¹ * dedekindEta u^2:=by
  rw[p4_aQ c,p4_aQ f,g,p4_bN f];simp only[one_div,mul_pow,inv_pow]
  calc cexp (π*I*z/12)^2*((s^2)⁻¹ * cexp (-π*I*((1-z)/2)^2/(3*z))^2*
      ((1+w)^2*jacobiTheta₂ ((1-u)/2) (3*u)^2))
    = (s^2)⁻¹ * ((1+w)^2*(cexp (π*I*z/12)*cexp (-π*I*((1-z)/2)^2/(3*z)))^2*
      jacobiTheta₂ ((1-u)/2) (3*u)^2):=by ring1
   _=3*(s^2)⁻¹ * (cexp (π*I*u/12)^2*
      jacobiTheta₂ ((1-u)/2) (3*u)^2):=by rw[i,mul_assoc (3:ℂ) w,l];ring1
 rw[m,k,mul_inv_rev,mul_inv_rev,inv_neg,inv_I,neg_neg,
  show -I*z*(3*(z⁻¹ * (3:ℂ)⁻¹ * I)*dedekindEta u^2)=
   -(I*I)*(z*z⁻¹)*(3*(3:ℂ)⁻¹)*dedekindEta u^2 by ring1,
  I_mul_I,neg_neg,one_mul,mul_inv_cancel₀ b,one_mul,mul_inv_cancel₀ three_ne_zero,one_mul]
open Finset in
private theorem p4_a9 {α : Type*} {F : α → ℂ} (c : Summable F) (a : α → ℕ)
  (S : ℕ → Finset α) (d : ∀ k p, a p = k → p ∈ S k) :
  HasSum (fun k => ∑ p ∈ (S k).filter (a · = k), F p) (∑' p, F p) := by
 let e:(Σ k,{p// a p=k}) ≃ α :=⟨fun s=>s.2.1,fun p=>⟨a p,p,rfl⟩,fun⟨_,_,rfl⟩=>rfl,fun _=>rfl⟩
 refine(HasSum.sigma ((Equiv.hasSum_iff e).mpr c.hasSum) fun k=>
  (Summable.subtype c {p | a p=k}).hasSum).congr_fun fun k=>
   ((_root_.tsum_subtype _ _).trans ?_).symm
 exact(tsum_eq_sum (s:=(S k).filter (a · = k)) fun p b=>
  Set.indicator_of_notMem (s:={p | a p=k}) (fun h=>b (mem_filter.mpr ⟨d k p h,h⟩)) F).trans
  (sum_congr rfl fun p b=>Set.indicator_of_mem (s:={p | a p=k}) (mem_filter.mp b).2 F)
open Finset in
private theorem p4_ba {q : ℂ} (c : ‖q‖ < 1) :
  HasSum (fun k : ℕ => (etaSqCoeff k : ℂ) * q ^ k) ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) :=
 let g (m:ℤ):ℂ:=(-1:ℂ)^m.natAbs*q^(m*(3*m-1)/2).toNat
 have l:=summable_geometric_of_lt_one (norm_nonneg q) c
 have b:Summable fun m=>‖g m‖:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>by
  simp only[g,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg q) c.le (p4_ay m))
  (Summable.of_nat_of_neg (f:=fun m=>‖q‖^m.natAbs) l
   (l.congr fun n=>by rw[Int.natAbs_neg,Int.natAbs_natCast]))
 have o:(-1:ℂ)≠0:=neg_ne_zero.mpr one_ne_zero
 by
 rw[p4_a8 c,sq,tsum_mul_tsum_of_summable_norm b b]
 let a (p:ℤ×ℤ):ℕ:=(p.1*(3*p.1-1)/2).toNat+(p.2*(3*p.2-1)/2).toNat
 refine(p4_a9 (summable_mul_of_summable_norm b b) a
  (fun k=>(range (2*k+1)×ˢ range (2*k+1)).image fun p:ℕ×ℕ=>((p.1:ℤ)-k,(p.2:ℤ)-k))
  fun k p d=>by
   have:=p4_ay p.1;have:=p4_ay p.2;dsimp only[a]at d
   exact mem_image.mpr ⟨((p.1+k).toNat,(p.2+k).toNat),
    mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
    Prod.ext (by dsimp only;omega) (by dsimp only;omega)⟩).congr_fun fun k=> ?_
 rw[sum_congr rfl fun(p:ℤ×ℤ) hp=>show g p.1*g p.2=(-1:ℂ)^(p.1+p.2)*q^k by
   have d:(p.1*(3*p.1-1)/2).toNat+(p.2*(3*p.2-1)/2).toNat=k:=(mem_filter.mp hp).2;dsimp only[g]
   rw[mul_mul_mul_comm,←pow_add,←pow_add,d,pow_add (-1:ℂ),p4_ax,p4_ax,←zpow_add₀ o],
  ← sum_mul,etaSqCoeff,sum_filter,sum_image fun _ _ _ _ h=>
   Prod.ext (by have:=(Prod.mk.inj h).1;omega) (by have:=(Prod.mk.inj h).2;omega),
  sum_product,Int.cast_sum]
 refine congrArg (· * q^k) (sum_congr rfl fun i _=> ?_)
 rw[Int.cast_sum];refine sum_congr rfl fun j _=> ?_
 have e:∀p:ℤ×ℤ,p.1*(3*p.1-1)+p.2*(3*p.2-1)=2*(k:ℤ)↔a p=k:=
  fun p=>by rcases p4_Z p.1;rcases p4_Z p.2;dsimp only[a];omega
 by_cases h:a ((i:ℤ)-k,(j:ℤ)-k)=k
 · rw[if_pos ((e _).mpr h),if_pos h,Int.cast_pow,Int.cast_neg,Int.cast_one,p4_ax]
 · rw[if_neg (mt (e _).mp h),if_neg h,Int.cast_zero]
open Finset in
private theorem p4_aT (k : ℕ) : |etaSqCoeff k| ≤ 2 * (k.sqrt : ℤ) + 1 := by
 let P (i j:ℕ):=((i:ℤ)-k)*(3*(i-k)-1)+((j:ℤ)-k)*(3*(j-k)-1)=2*k
 rw[etaSqCoeff];refine((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _=>
  ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _=>show _≤(if P i j then (1:ℤ) else 0)by
   dsimp only[P];split_ifs;exacts[(abs_neg_one_pow _).le,abs_zero.le])).trans
   (show _≤(if((i:ℤ)-k).natAbs≤k.sqrt then (1:ℤ) else 0)by
   rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one];split_ifs with d
   · exact Nat.cast_le.mpr (card_le_one.mpr fun a o b n=>by
      have g:=(mem_filter.mp o).2;have f:=(mem_filter.mp n).2;dsimp only[P]at g f
      have:(((a:ℤ)-k)-(b-k))*(3*(a-k+(b-k))-1)=0:=by
       linear_combination g-f
      rcases mul_eq_zero.mp this with _ | _<;>omega)
   · rw[card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j l=>d (Nat.le_sqrt.mpr (by
      have e:=(mem_filter.mp l).2;dsimp only[P]at e
      have p1:=(p4_Z ((i:ℤ)-k)).2.2;have p2:=(p4_Z ((j:ℤ)-k)).1
      have c:(((i:ℤ)-k).natAbs:ℤ)*((i:ℤ)-k).natAbs≤k:=by
       rw[←sq,Int.natAbs_sq];omega
      exact Int.le_of_ofNat_le_ofNat c))),Nat.cast_zero]))).trans ?_
 rw[←sum_filter (p:=fun i:ℕ=>((i:ℤ)-k).natAbs≤k.sqrt),sum_const,nsmul_eq_mul,mul_one]
 have m:((range (2*k+1)).filter (fun i:ℕ=>((i:ℤ)-k).natAbs≤k.sqrt)).card≤
   2*k.sqrt+1:=(card_le_card (t:=Icc (k-k.sqrt) (k+k.sqrt)) fun i d=>by
  have h:=(mem_filter.mp d).2
  exact mem_Icc.mpr ⟨by omega,by omega⟩).trans (by rw[Nat.card_Icc];omega)
 exact_mod_cast m
open Finset in
private theorem p4_bO {n : ℕ} (h7 : 7 ≤ n) : |(newform11Coeff n : ℝ)| ≤ 2 * (n : ℝ) ^ 2 := by
 suffices h : |newform11Coeff n| ≤ 2*(n:ℤ)^2 by
  exact_mod_cast h
 rw[newform11Coeff,if_neg (by omega)];set m:=n-1
 have a:∀k:ℕ,k<n→(2*(k.sqrt:ℤ)+1)^2≤9*(n:ℤ):=fun k hk=>by
  have h1:(k.sqrt:ℤ)^2≤k:=by have:=Int.ofNat_le.mpr k.sqrt_le';push_cast at this;exact this
  have h2:0≤((k.sqrt:ℤ)-2)^2:=sq_nonneg _;have d:0≤(k.sqrt:ℤ)^2:=sq_nonneg _
  have:9*(n:ℤ)-(2*(k.sqrt:ℤ)+1)^2=9*(n-(k+1))+9*(k-(k.sqrt:ℤ)^2)+4*(k.sqrt:ℤ)^2+
     ((k.sqrt:ℤ)-2)^2+4:=by ring1
  omega
 refine((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j c=>show _≤9*(n:ℤ)by
  rw[abs_mul];have:=mem_range.mp c
  refine(mul_le_mul (p4_aT _) (p4_aT _) (abs_nonneg _) (by omega)).trans ?_
  have g:=a (m-11*j) (by omega);have f:=a j (by omega)
  have b:((2*((m-11*j).sqrt:ℤ)+1)*(2*(j.sqrt:ℤ)+1))^2≤(9*(n:ℤ))^2:=by
   rw[mul_pow,sq (9*(n:ℤ))];exact mul_le_mul g f (sq_nonneg _) (by omega)
  exact le_of_sq_le_sq b (by omega)).trans
  (by simp only[sum_const,card_range,nsmul_eq_mul];exact le_rfl))).trans ?_
 have e:((m/11:ℕ):ℤ)*11≤(n:ℤ)-1:=
  (show((m/11:ℕ):ℤ)*11≤m by exact_mod_cast Nat.div_mul_le_self m 11).trans (by omega)
 have d2:((m/11:ℕ):ℤ)*11*n≤((n:ℤ)-1)*n:=Int.mul_le_mul_of_nonneg_right e (by omega)
 have d3:90*(n:ℤ)≤13*(n:ℤ)^2:=by
  have:90≤13*(n:ℤ):=by omega
  have h:=Int.mul_le_mul_of_nonneg_right this (Nat.cast_nonneg n);rwa[mul_assoc,←sq]at h
 have i9:11*(2*(n:ℤ)^2-(((m/11+1:ℕ):ℤ)*(9*n)))=
   9*(((n:ℤ)-1)*n-((m/11:ℕ):ℤ)*11*n)+(13*(n:ℤ)^2-90*n):=by
  rw[Nat.cast_add,Nat.cast_one];ring1
 omega
private theorem p4_af : newform11Coeff 0 = 0 := rfl
open Complex Real Finset in
private theorem p4_G : HasFourierExpansion newform11 (fun n => (newform11Coeff n : ℂ)) :=
 fun z g=>
 let q:=p4_m z
 have b:=p4_aP g
 have f:=norm_nonneg q
 have c:=(norm_pow q 11).trans_lt (pow_lt_one₀ f b (by norm_num1))
 have a:∀w,‖w‖<1→Summable fun k=>‖(etaSqCoeff k:ℂ)*w^k‖:=fun w i=>
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>by
   rw[norm_mul,norm_pow,norm_intCast]
   refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg w) k)
   have l : |etaSqCoeff k| ≤ 3*((k:ℤ)+1):=(p4_aT k).trans (by have:=k.sqrt_le_self;omega)
   exact_mod_cast l)
   ((((summable_pow_mul_geometric_of_norm_lt_one 1 (by
    rwa[Real.norm_of_nonneg (norm_nonneg w)])).add
    (summable_geometric_of_lt_one (norm_nonneg w) i)).mul_left 3).congr fun k=>
     show 3*((k:ℝ)^1*‖w‖^k+‖w‖^k)=3*(k+1)*‖w‖^k by ring1)
 let F (p:ℕ×ℕ):ℂ:=etaSqCoeff p.1*q^p.1*(etaSqCoeff p.2*(q^11)^p.2)
 have o:newform11 z=q* ∑' p,F p:=by
  rw[←tsum_mul_tsum_of_summable_norm (a q b) (a _ c),(p4_ba b).tsum_eq,(p4_ba c).tsum_eq,newform11,
   dedekindEta,dedekindEta,p4_J,p4_J,show p4_m (11*z)=q^11 by
    have:=p4_9 11 z;rw[Nat.cast_ofNat,mul_assoc (2*(π:ℂ)*I)]at this;exact this]
  have e:cexp (π*I*z/12)^2*cexp (π*I*(11*z)/12)^2=q:=by
   simp only[q,p4_m,←Complex.exp_nat_mul,←Complex.exp_add,Nat.cast_ofNat]
   exact congrArg cexp (by ring1)
  simp only[mul_pow];linear_combination (∏' n:ℕ,(1-q^(n+1)))^2*(∏' n:ℕ,(1-(q^11)^(n+1)))^2*e
 by
 rw[o,←hasSum_nat_add_iff' 1]
 simp only[Finset.range_one,Finset.sum_singleton,p4_af,Int.cast_zero,zero_mul,sub_zero,p4_9]
 exact(((p4_a9 (summable_mul_of_summable_norm (a q b) (a _ c)) (fun p=>p.1+11*p.2)
  (fun m=>(range (m/11+1)).image fun j=>(m-11*j,j)) fun m p h=>
   mem_image.mpr ⟨p.2,mem_range.mpr (by omega),
    Prod.ext (by dsimp only at h ⊢;omega) rfl⟩).congr_fun fun m=>
   show(newform11Coeff (m+1):ℂ)*q^m=_ by
   symm;rw[filter_true_of_mem fun p h=>by
    rcases mem_image.mp h with⟨j,d,rfl⟩;have:=mem_range.mp d;omega,
    sum_image fun _ _ _ _ h=>(Prod.mk.inj h).2,
    show newform11Coeff (m+1)=_ from if_neg m.succ_ne_zero,Nat.add_sub_cancel,Int.cast_sum,sum_mul]
   exact sum_congr rfl fun j d=>by
    rw[Int.cast_mul,←pow_mul,mul_mul_mul_comm,←pow_add,
     show m-11*j+11*j=m by have:=mem_range.mp d;omega]).mul_left q).congr_fun
  fun m=>by rw[pow_succ'];ring1
private theorem p4_e (a b c d : ℤ) : mat2 a b c d 0 0 = a := rfl
private theorem p4_f (a b c d : ℤ) : mat2 a b c d 0 1 = b := rfl
private theorem p4_b (a b c d : ℤ) : mat2 a b c d 1 0 = c := rfl
private theorem p4_c (a b c d : ℤ) : mat2 a b c d 1 1 = d := rfl
private def p4_j (A : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := A 0 0*A 1 1-A 0 1*A 1 0
private def p4_y (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
 mat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0)
private theorem p4_H {A B : Matrix (Fin 2) (Fin 2) ℤ} (a : A 0 0 = B 0 0) (b : A 0 1 = B 0 1)
  (c : A 1 0 = B 1 0) (d : A 1 1 = B 1 1) : A = B :=
 Matrix.ext fun i j=>match i,j with
  | ⟨0,_⟩,⟨0,_⟩=>a | ⟨0,_⟩,⟨1,_⟩=>b | ⟨1,_⟩,⟨0,_⟩=>c | ⟨1,_⟩,⟨1,_⟩=>d
private theorem p4_i (A B : Matrix (Fin 2) (Fin 2) ℤ) (i j) :
  (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by rw[Matrix.mul_apply,Fin.sum_univ_two]
private theorem p4_V (a b c d e f g h : ℤ) : mat2 a b c d * mat2 e f g h =
  mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) :=
 p4_H (p4_i _ _ 0 0) (p4_i _ _ 0 1) (p4_i _ _ 1 0) (p4_i _ _ 1 1)
private theorem p4_K {a b c d e f u v : ℤ} (h0 : a = e) (h1 : b = f) (h2 : c = u) (h3 : d = v) :
  mat2 a b c d = mat2 e f u v := h0▸h1▸h2▸h3▸rfl
private theorem p4_g {a b c d : ℤ} (h : a * d - b * c = 1) : IsSL2Z (mat2 a b c d) := h
private theorem p4_o (r : ℤ) : IsSL2Z (mat2 0 (-1) 1 r) := by change 0*r - -1*1=1;rw[zero_mul];rfl
private theorem p4_bb (k : ℤ) : IsSL2Z (mat2 1 k 0 1) := by change 1*1-k*0=1;rw[mul_zero];rfl
private theorem p4_bc (A B) : p4_j (A * B) = p4_j A * p4_j B := by
 simp only[p4_j,p4_i];ring1
private theorem p4_s {A B : Matrix (Fin 2) (Fin 2) ℤ} (a : IsSL2Z A) (b : IsSL2Z B) :
  IsSL2Z (A * B) := by rw[IsSL2Z,←p4_j,p4_bc,show p4_j A=1 from a,show p4_j B=1 from b,mul_one]
private theorem p4_ag {A} (h : IsSL2Z A) : IsSL2Z (p4_y A) := show A 1 1*A 0 0 - -A 0 1*-A 1 0=1 by
  rw[mul_comm (A 1 1),neg_mul_neg];exact h
private theorem p4_l {A} (h : IsSL2Z A) : 0 < p4_j A := (show p4_j A=1 from h)▸zero_lt_one
private theorem p4_aA {A} (h : IsSL2Z A) : A * p4_y A = mat2 1 0 0 1 := by
  have e:A 0 0*A 1 1-A 0 1*A 1 0=1:=h
  refine p4_H ?_ ?_ ?_ ?_<;>simp only[p4_y,p4_i,p4_e,p4_f,p4_b,p4_c]
  exacts[by rw[mul_neg,←sub_eq_add_neg];exact e,by ring1,by ring1,
   by rw[mul_neg,add_comm,←sub_eq_add_neg,mul_comm (A 1 1),mul_comm (A 1 0)];exact e]
private theorem p4_an {A} (h : IsSL2Z A) : p4_y A * A = mat2 1 0 0 1 := by
  have e:A 0 0*A 1 1-A 0 1*A 1 0=1:=h
  refine p4_H ?_ ?_ ?_ ?_<;>simp only[p4_y,p4_i,p4_e,p4_f,p4_b,p4_c]
  exacts[by rw[neg_mul,←sub_eq_add_neg,mul_comm (A 1 1)];exact e,by ring1,by ring1,
   by rw[neg_mul,add_comm,←sub_eq_add_neg,mul_comm (A 1 0)];exact e]
private theorem p4_aB (A) : A * mat2 1 0 0 1 = A := by
 refine p4_H ?_ ?_ ?_ ?_<;>(simp only[p4_i,p4_e,p4_f,p4_b,p4_c];ring1)
private theorem p4_bd (A : Matrix (Fin 2) (Fin 2) ℤ) : mat2 1 0 0 1 * A = A := by
 refine p4_H ?_ ?_ ?_ ?_<;>(simp only[p4_i,p4_e,p4_f,p4_b,p4_c];ring1)
private theorem p4_1 (k : ℤ) (z : ℂ) : moebiusAct (mat2 1 k 0 1) z = z + k := by
 simp only[moebiusAct,p4_e,p4_f,p4_b,p4_c,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,
  div_one]
private theorem p4_be (z : ℂ) : moebiusAct (mat2 1 0 0 1) z = z := by
 rw[p4_1,Int.cast_zero,add_zero]
private theorem p4_aU (z : ℂ) : moebiusAct (mat2 0 (-1) 1 0) z = -1 / z := by
 simp only[moebiusAct,p4_e,p4_f,p4_b,p4_c,Int.cast_zero,Int.cast_neg,Int.cast_one,zero_mul,zero_add,
  one_mul,add_zero]
open Complex in
private theorem p4_I {A} (hA : 0 < p4_j A) {z : ℂ} (hz : 0 < z.im) :
  (A 1 0 : ℂ) * z + A 1 1 ≠ 0 := fun h => by
 have hi:=congrArg Complex.im h;rw[add_im,mul_im,intCast_re,intCast_im,zero_mul,add_zero,intCast_im,
  add_zero,zero_im]at hi
 have c:A 1 0=0:=Int.cast_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hz.ne')
 rw[c,Int.cast_zero,zero_mul,zero_add]at h;have d:A 1 1=0:=Int.cast_eq_zero.mp h
 rw[p4_j,c,d]at hA;omega
open Complex in
private theorem p4_aC (A) (z : ℂ) :
  (moebiusAct A z).im = (p4_j A : ℝ) * z.im / ‖(A 1 0 : ℂ) * z + A 1 1‖ ^ 2 := by
 simp only[moebiusAct,p4_j,div_im,add_re,add_im,mul_re,mul_im,intCast_re,intCast_im,Complex.sq_norm,
  normSq_apply,Int.cast_sub,Int.cast_mul];ring1
private theorem p4_N {A} (hA : 0 < p4_j A) {z : ℂ} (hz : 0 < z.im) : 0 < (moebiusAct A z).im :=
 (p4_aC A z).symm▸div_pos (mul_pos (Int.cast_pos.mpr hA) hz)
  (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (p4_I hA hz)))
private theorem p4_ao (A : Matrix (Fin 2) (Fin 2) ℤ) {B}
  (b : 0 < p4_j B) {z : ℂ} (a : 0 < z.im) (i : Fin 2) :
  ((A i 0 : ℂ) * moebiusAct B z + A i 1) * ((B 1 0 : ℂ) * z + B 1 1) =
   ((A * B) i 0 : ℂ) * z + (A * B) i 1 := by
 simp only[moebiusAct,add_mul,mul_assoc,div_mul_cancel₀ _ (p4_I b a),p4_i];push_cast;ring1
private theorem p4_ab (A) {B} (b : 0 < p4_j B) {z : ℂ} (a : 0 < z.im) :
  moebiusAct A (moebiusAct B z) = moebiusAct (A * B) z := by
 rw[moebiusAct,←mul_div_mul_right _ _ (p4_I b a),p4_ao A b a 0,p4_ao A b a 1];rfl
private theorem p4_aD {f : ℂ → ℂ} {h g} (b : IsSL2Z g)
  (c : ∀ w, 0 < w.im → slashTwo f h w = f w) {z : ℂ} (a : 0 < z.im) :
  slashTwo f (h * g) z = slashTwo f g z := by
 rw[slashTwo,←p4_ab h (p4_l b) a,←p4_ao h (p4_l b) a 1,mul_zpow,mul_comm (_^_),mul_assoc,←slashTwo,
  c _ (p4_N (p4_l b) a)];rfl
private theorem p4_aE {q} (hq : Nat.Prime q) {x : ℤ} (h : ¬ (q : ℤ) ∣ x) : x.gcd q = 1 :=
 (hq.eq_one_or_self_of_dvd _ (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right x q))).resolve_right
  fun e=>h (by have d:=Int.gcd_dvd_left x q;rwa[e]at d)
private theorem p4_aV {A} (c : IsSL2Z A) (b : A 1 0 = 0) :
  A = mat2 1 (A 0 1) 0 1 ∨ A = mat2 (-1) 0 0 (-1) * mat2 1 (-A 0 1) 0 1 := by
 have a:A 0 0*A 1 1=1:=by
  have h:A 0 0*A 1 1-A 0 1*A 1 0=1:=c;rw[b,mul_zero,sub_zero]at h;exact h
 rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ a) with h | h
 · exact Or.inl (p4_H h rfl b (by rwa[h,one_mul]at a))
 · refine Or.inr (by
    rw[p4_V];exact p4_H (by simp only[p4_e,h];rfl) (by simp only[p4_f];ring1) b
     (by simp only[p4_c];rw[h]at a;omega))
open Complex Real in
private def p4_u (A : Matrix (Fin 2) (Fin 2) ℤ) (e : ℤ) : Prop := IsSL2Z A∧∀w,0<w.im→
  dedekindEta (moebiusAct A w)^2=cexp (e*π*I/6)*((A 1 0:ℂ)*w+A 1 1)*dedekindEta w^2
private def p4_z (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
 InGamma0 11 A∧∀w,0<w.im→slashTwo newform11 A w=newform11 w
private theorem p4_D {A B e f} (h : p4_u A e) (m : A = B) (x : e = f) : p4_u B f := m▸x▸h
open Complex Real in
private theorem p4_t {A B : Matrix (Fin 2) (Fin 2) ℤ} {a b} (ha : p4_u A a)
  (hb : p4_u B b) : p4_u (A * B) (a + b) :=
 ⟨p4_s ha.1 hb.1,fun w hw=>by
  rw[←p4_ab _ (p4_l hb.1) hw,ha.2 _ (p4_N (p4_l hb.1) hw),hb.2 w hw,←p4_ao _ (p4_l hb.1) hw 1,
   Int.cast_add,add_mul,add_mul,add_div,Complex.exp_add];ring1⟩
open Complex Real in
private theorem p4_W : p4_u (mat2 0 (-1) 1 0) (-3) := ⟨p4_g rfl,fun w hw=>by
  rw[show cexp (((-3:ℤ):ℂ)*π*I/6)=-I by
   rw[show((-3:ℤ):ℂ)*π*I/6=((-(π/2):ℝ):ℂ)*I by
    push_cast;ring1,exp_mul_I,←ofReal_cos,←ofReal_sin,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,
    Real.sin_pi_div_two,ofReal_zero,zero_add,ofReal_neg,ofReal_one,neg_one_mul],
   p4_aU,p4_b,p4_c,Int.cast_one,Int.cast_zero,one_mul,add_zero]
  exact p4_aS hw⟩
private theorem p4_2 : p4_u (mat2 (-1) 0 0 (-1)) (-6) := p4_D (p4_t p4_W p4_W) (by rw[p4_V];rfl) rfl
open Complex Real in
private theorem p4_O (k : ℤ) : p4_u (mat2 1 k 0 1) k := by
 have a:p4_u (mat2 1 1 0 1) 1:=⟨p4_g rfl,fun w _=>by
  simp only[p4_1,p4_b,p4_c,Int.cast_zero,Int.cast_one,zero_mul,zero_add,mul_one,p4_bM,mul_pow,
   ←Complex.exp_nat_mul,Nat.cast_ofNat];exact congrArg (· * _) (congrArg cexp (by ring1))⟩
 have b:p4_u (mat2 1 (-1) 0 1) (-1):=⟨p4_g rfl,fun w h=>by
  have s:=a.2 (w+(-1:ℤ)) (by rwa[p4_T])
  simp only[p4_1,p4_b,p4_c,Int.cast_one,Int.cast_zero,Int.cast_neg,zero_mul,zero_add,mul_one,
   neg_add_cancel_right]at s ⊢
  rw[s,←mul_assoc,←Complex.exp_add,show(-1:ℂ)*π*I/6+1*π*I/6=0 by ring1,Complex.exp_zero,one_mul]⟩
 exact Int.induction_on k ⟨p4_g rfl,fun _ _=>by simp only[p4_1,p4_b,p4_c,Int.cast_zero,
   Int.cast_one,add_zero,zero_add,zero_mul,zero_div,Complex.exp_zero,one_mul]⟩
  (fun i h=>p4_D (p4_t a h) (by rw[p4_V];exact p4_K (by ring1) (by ring1) rfl (by ring1))
   (add_comm 1 _))
  (fun i h=>p4_D (p4_t b h) (by rw[p4_V];exact p4_K (by ring1) (by ring1) rfl (by ring1))
   (by ring1))
open Complex Real in
private theorem p4_ap {A B : Matrix (Fin 2) (Fin 2) ℤ} {e f} (a : p4_u A e) (b : p4_u B f)
  (j : B 0 0 = A 0 0) (i : B 0 1 = 11 * A 0 1) (c : A 1 0 = 11 * B 1 0) (d : B 1 1 = A 1 1)
  (h : (e + f) % 12 = 0) : p4_z A :=
 ⟨⟨a.1,B 1 0,c⟩,fun w hw=>
  let ⟨m,hm⟩:=Int.dvd_of_emod_eq_zero h
  have hx:cexp (e*π*I/6)*cexp (f*π*I/6)=1:=by
   rw[←Complex.exp_add,show(e:ℂ)*π*I/6+f*π*I/6=((e+f:ℤ):ℂ)*π*I/6 by rw[Int.cast_add];ring1,hm,
    show((12*m:ℤ):ℂ)*π*I/6=(m:ℂ)*(2*π*I)by
     rw[Int.cast_mul,Int.cast_ofNat];ring1,
    Complex.exp_int_mul,exp_two_pi_mul_I,one_zpow]
  have g:11*moebiusAct A w=moebiusAct B (11*w):=by
   simp only[moebiusAct,j,i,c,d];push_cast;ring1
  have k:(B 1 0:ℂ)*(11*w)+B 1 1=(A 1 0:ℂ)*w+A 1 1:=by
   rw[c,d,Int.cast_mul,Int.cast_ofNat];ring1
  by
  rw[slashTwo,newform11,g,a.2 w hw,b.2 _ (p4_S hw),k];change _=dedekindEta w^2*dedekindEta (11*w)^2
  linear_combination (hx+p4_U (p4_I (p4_l a.1) hw)*cexp (e*π*I/6)*
   cexp (f*π*I/6))*dedekindEta w^2*dedekindEta (11*w)^2⟩
private theorem p4_bf {A B : Matrix (Fin 2) (Fin 2) ℤ} (a : p4_z A) (b : p4_z B) : p4_z (A * B) :=
 ⟨⟨p4_s a.1.1 b.1.1,(p4_i _ _ 1 0).symm▸dvd_add (dvd_mul_of_dvd_left a.1.2 _)
  (dvd_mul_of_dvd_right b.1.2 _)⟩,fun _ h=>(p4_aD b.1.1 a.2 h).trans (b.2 _ h)⟩
private theorem p4_aF {A M} (m : p4_z M) (h : p4_z (A * M)) : p4_z A :=
 (show A*M*p4_y M=A by rw[mul_assoc,p4_aA m.1.1,p4_aB])▸
  p4_bf h ⟨⟨p4_ag m.1.1,dvd_neg.mpr m.1.2⟩,fun w hw=>by
   have s:=p4_aD (p4_ag m.1.1) m.2 hw
   simp only[p4_aA m.1.1,slashTwo,p4_be,p4_b,p4_c,Int.cast_zero,Int.cast_one,zero_mul,zero_add,
    one_zpow,one_mul]at s;exact s.symm⟩
private theorem p4_aW (k : ℤ) : p4_z (mat2 1 k 0 1) :=
 p4_ap (p4_O k) (p4_O (11*k)) rfl rfl rfl rfl (by omega)
private theorem p4_aX : p4_z (mat2 (-1) 0 0 (-1)) := p4_ap p4_2 p4_2 rfl rfl rfl rfl rfl
private theorem p4_bP (k : ℤ) : p4_z (mat2 1 0 (11 * k) 1) := by
 have a:∀m:ℤ,p4_u (mat2 1 0 (-m) 1) (m-12):=fun m=>p4_D (p4_t (p4_t p4_2 p4_W) (p4_t (p4_O m) p4_W))
   (by simp only[p4_V];exact p4_K (by ring1) (by ring1) (by ring1) (by ring1)) (by omega)
 exact p4_ap (p4_D (a (-(11*k))) (p4_K rfl rfl (neg_neg _) rfl) rfl)
  (p4_D (a (-k)) (p4_K rfl rfl (neg_neg _) rfl) rfl) rfl rfl rfl rfl (by omega)
private theorem p4_bQ {r} (h1 : -5 ≤ r) (h2 : r ≤ 5) (h0 : r ≠ 0) :
  ∃ u s : ℤ, p4_z (mat2 r u (-11) s) :=
 have e:∀u v,p4_u (mat2 (-v) (-1) (u*v+1) u) (u-v-15):=fun u v=>
  p4_D (p4_t (p4_t p4_W (p4_t (p4_O u) p4_W)) (p4_t p4_2 (p4_t (p4_O (-v)) p4_W)))
   (by simp only[p4_V];exact p4_K (by ring1) (by ring1) (by ring1) (by ring1)) (by ring1)
 have f:∀a b,p4_u (mat2 a (1-a*b) (-1) b) (-9-a-b):=fun a b=>
  p4_D (p4_t p4_2 (p4_t (p4_O (-a)) (p4_t p4_W (p4_O (-b)))))
   (by simp only[p4_V];exact p4_K (by ring1) (by ring1) (by ring1) (by ring1)) (by ring1)
 have c:∀a b,a*b=-10→(6-2*(a+b))%12=0→∃u s,p4_z (mat2 a u (-11) s):=
  fun a b h _=>⟨1,b,p4_ap (p4_D (p4_t p4_2 (e (-b) a))
   (by rw[p4_V];exact p4_K (by ring1) (by ring1) (by linear_combination h) (by ring1)) rfl)
   (p4_D (f a b) (p4_K rfl (by rw[h];rfl) rfl rfl:_=mat2 a 11 (-1) b) rfl)
   rfl rfl rfl rfl (by omega)⟩
 have d:∀a b,a*b=12→∃u s,p4_z (mat2 a u (-11) s):=fun a b h=>
  ⟨-1,b,p4_ap (p4_D (e b (-a)) (p4_K (by ring1) rfl (by rw[show b*-a+1=1-a*b by ring1,h];rfl) rfl)
   rfl)
   (p4_D (f a b) (p4_K rfl (by rw[h];rfl) rfl rfl:_=mat2 a (-11) (-1) b) rfl)
   rfl rfl rfl rfl (by omega)⟩
 by
 obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl:
  r=-5∨r=-4∨r=-3∨r=-2∨r=-1∨r=1∨r=2∨r=3∨r=4∨r=5:=by omega
 exacts[c (-5) 2 rfl rfl,d (-4) (-3) rfl,d (-3) (-4) rfl,c (-2) 5 rfl rfl,c (-1) 10 rfl rfl,
  c 1 (-10) rfl rfl,c 2 (-5) rfl rfl,d 3 4 rfl,d 4 3 rfl,c 5 (-2) rfl rfl]
private theorem p4_bg {n : ℕ}
  (l : ∀ m < n, ∀ A, InGamma0 11 A → ∀ c, A 1 0 = 11 * c → c.natAbs = m → p4_z A)
  {A} (y : InGamma0 11 A) (c : ℤ) (cp : 0 < c) (p : A 1 0 = 11 * c)
  (hn : c.natAbs = n) : p4_z A :=
 let a:=(2*A 1 1+c)/(2*c)
 let b:=A 1 1-a*c
 let k:=(a+5)/11
 let r:=a-11*k
 have o:b.natAbs<n:=by
  have:=Int.emod_nonneg (2*A 1 1+c) (by omega:2*c≠0)
  have:=Int.emod_lt_of_pos (2*A 1 1+c) (by omega:0<2*c)
  have e:=Int.mul_ediv_add_emod (2*A 1 1+c) (2*c);rw[show 2*c*a=2*(a*c)by ring1]at e;omega
 let B:=A*mat2 1 (-k) 0 1
 by
 refine p4_aF (p4_aW (-k)) ?_;have g:=p4_s y.1 (p4_bb (-k))
 have j:B 1 0=11*c:=by simp only[B,p4_i,p4_e,p4_b,p];ring1
 have i:B 1 1=r*c+b:=by simp only[B,p4_i,p4_f,p4_c,p,b,r];ring1
 rcases eq_or_ne r 0 with f | f
 · rw[f,zero_mul,zero_add]at i
   have x:B 1 1≠0:=fun e=>absurd (Int.le_of_dvd zero_lt_one (⟨-B 0 1*c,by
    have h:B 0 0*B 1 1-B 0 1*B 1 0=1:=g;rw[j,e]at h;linear_combination -h⟩:(11:ℤ)∣1)) (by omega)
   set t:=-(c/B 1 1);have d:(B*mat2 1 0 (11*t) 1) 1 0=11*(c % B 1 1):=by
    simp only[p4_i,p4_e,p4_b,j,t];linear_combination -11*Int.mul_ediv_add_emod c (B 1 1)
   refine p4_aF (p4_bP t) (l _ (lt_trans ?_ o) _ ⟨p4_s g (p4_g (by ring1)),_,d⟩ _ d rfl)
   have z:=Int.emod_nonneg c x;have w:=Int.emod_lt_abs c x
   rw[i]at z w ⊢;rw[Int.abs_eq_natAbs]at w;omega
 · have q :-5≤r∧r≤5:=by
    have:=Int.emod_nonneg (a+5) (by norm_num1:(11:ℤ)≠0)
    have:=Int.emod_lt_of_pos (a+5) (by norm_num1:(0:ℤ)<11)
    have:=Int.mul_ediv_add_emod (a+5) 11;omega
   rcases p4_bQ q.1 q.2 f with⟨u,s,v⟩
   have d:(B*mat2 r u (-11) s) 1 0=11*-b:=by
    simp only[p4_i,p4_e,p4_b,j,i];ring1
   exact p4_aF v (l _ ((Int.natAbs_neg b).symm▸o) _ ⟨p4_s g v.1.1,_,d⟩ _ d rfl)
private theorem p4_E {g} (b : InGamma0 11 g) {z : ℂ} (f : 0 < z.im) :
  slashTwo newform11 g z = newform11 z := by
 suffices ∀n,∀A,InGamma0 11 A→∀c,A 1 0=11*c→c.natAbs=n→p4_z A by
  rcases b.2 with⟨c,a⟩;exact(this _ g b c a rfl).2 z f
 intro n;induction n using Nat.strong_induction_on with | h n ih=>
  intro A hA c a hn;rcases lt_trichotomy c 0 with hl | rfl | hp
  · have d:(A*mat2 (-1) 0 0 (-1)) 1 0=11*-c:=by
     simp only[p4_i,p4_e,p4_b,a];ring1
    exact p4_aF p4_aX (p4_bg ih ⟨p4_s hA.1 p4_aX.1.1,_,d⟩ (-c) (by omega) d
     ((Int.natAbs_neg c).trans hn))
  · rcases p4_aV hA.1 (a.trans (mul_zero 11)) with e | e;exacts[e▸p4_aW _,e▸p4_bf p4_aX (p4_aW _)]
  · exact p4_bg ih hA c hp a hn
open Complex in
private theorem p4_P {z : ℂ} (a : 0 < z.im) :
  newform11 (-1 / (11 * z)) = -11 * z ^ 2 * newform11 z := by
 rw[newform11,show(11:ℂ)*(-1/(11*z))=-1/z by
  rw[←mul_div_assoc,mul_div_mul_left _ _ p4_F],p4_aS (p4_S a),p4_aS a,newform11]
 linear_combination 11*z^2*dedekindEta z^2*dedekindEta (11*z)^2*I_sq
private theorem p4_bh {g} (b : IsSL2Z g) :
  InGamma0 11 g ∨ ∃ h r, InGamma0 11 h ∧ g = h * mat2 0 (-1) 1 r := by
 by_cases a:(11:ℤ)∣g 1 0;· exact Or.inl ⟨b,a⟩
 rcases Int.isCoprime_iff_gcd_eq_one.mpr (p4_aE p4_7 a) with⟨u,v,e⟩
 set R:=mat2 0 (-1) 1 (u*g 1 1);have c:=p4_o (u*g 1 1)
 exact Or.inr ⟨g*p4_y R,_,⟨p4_s b (p4_ag c),-v*g 1 1,by
  simp only[R,p4_y,p4_i,p4_e,p4_f,p4_b,p4_c]
  linear_combination g 1 1*e⟩,by rw[mul_assoc,p4_an c,p4_aB]⟩
private theorem p4_bi (r : ℤ) {z : ℂ} (c : 0 < z.im) :
  slashTwo newform11 (mat2 0 (-1) 1 r) z = -(1 / 11 : ℂ) * newform11 ((z + r) / 11) :=
 have a:0<(z+(r:ℂ)).im:=(p4_T z r).symm▸c
 have d:=p4_C a
 have b:(11:ℂ)*((z+r)/11)=z+r:=mul_div_cancel₀ _ p4_F
 by
 simp only[slashTwo,moebiusAct,p4_e,p4_f,p4_b,p4_c,Int.cast_zero,Int.cast_neg,Int.cast_one,zero_mul,
  zero_add,one_mul,p4_ae]
 rw[←b,p4_P ((p4_ak (z+r)).symm▸div_pos a p4_q),b,←mul_assoc]
 refine congrArg (· * _) ?_
 rw[div_pow,show((z+(r:ℂ))^2)⁻¹ * (-11*((z+r)^2/11^2))=((z+(r:ℂ))^2)⁻¹ * (z+r)^2*(-11/11^2)by ring1,
  inv_mul_cancel₀ (pow_ne_zero 2 d),one_mul,sq (11:ℂ),neg_div,div_mul_cancel_left₀ p4_F,one_div]
open Complex Real in
private theorem p4_bj {f a} (d : HasFourierExpansion f a) (k : ℕ) {y0}
  (b : 0 < y0) : Summable fun m => ‖a (m + k)‖ * p4_a (m * y0) :=
 have e:=half_pos b
 let c:ℂ:=((y0/2:ℝ):ℂ)*I
 by
 exact Summable.of_nonneg_of_le (fun _=>mul_nonneg (norm_nonneg _) (exp_nonneg _)) (fun m=>by
  dsimp only[Function.comp_apply];rw[norm_mul,p4_9,norm_pow,p4_Y,p4_x,p4_a,p4_a,←Real.exp_nat_mul,
   mul_assoc ‖a (m+k)‖,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)
  rw[Nat.cast_add,show -2*π*(m*y0)=((m:ℝ)+k)*(-2*π*(y0/2))+2*π*k*(y0/2)-π*m*y0 by ring1]
  exact sub_le_self _ (mul_nonneg (mul_nonneg pi_pos.le (Nat.cast_nonneg m)) b.le))
  (((d c (p4_8 e)).summable.norm.comp_injective (add_left_injective k)).mul_right
   (rexp (2*π*k*(y0/2))))
open Real in
private theorem p4_ah (k : ℕ) {f a} {y0} (b : 0 < y0)
  (g : HasFourierExpansion f a) (l : ∀ j < k, a j = 0) :
  ∃ C : ℝ, 0 < C ∧ ∀ z, y0 ≤ z.im → ‖f z‖ ≤ C * p4_a (k * z.im) :=
 have hs:=p4_bj g k b
 let S:=∑' m,‖a (m+k)‖*p4_a (m*y0)
 by
 refine⟨1+S,add_pos_of_pos_of_nonneg zero_lt_one
  (tsum_nonneg fun m=>mul_nonneg (norm_nonneg _) (exp_nonneg _)),fun z e=> ?_⟩
 have i:=(hasSum_nat_add_iff' k).mpr (g z (b.trans_le e))
 rw[Finset.sum_eq_zero fun j h=>by rw[l j (Finset.mem_range.mp h),zero_mul],sub_zero]at i
 have le:∀m,‖a (m+k)*Complex.exp (2*π*Complex.I*(m+k:ℕ)*z)‖≤
   ‖a (m+k)‖*p4_a (m*y0)*p4_a (k*z.im):=fun m=>by
  rw[norm_mul,p4_9,norm_pow,p4_Y,mul_assoc];simp only[p4_a,←exp_nat_mul,←exp_add,Nat.cast_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)
  rw[show((m:ℝ)+k)*(-2*π*z.im)=(-2*π*(m*y0)+-2*π*(k*z.im))-2*π*m*(z.im-y0)by ring1]
  exact sub_le_self _ (mul_nonneg (mul_nonneg two_pi_pos.le (Nat.cast_nonneg m)) (sub_nonneg.mpr e))
 have d:=hs.mul_right (p4_a (k*z.im))
 have c:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) le d
 rw[←i.tsum_eq]
 refine((norm_tsum_le_tsum_norm c).trans (c.tsum_le_tsum le d)).trans ?_
 rw[tsum_mul_right,add_mul,one_mul];exact le_add_of_nonneg_left (exp_nonneg _)
private theorem p4_aY {y0} (h : 0 < y0) :
  ∃ C : ℝ, 0 < C ∧ ∀ z, y0 ≤ z.im → ‖newform11 z‖ ≤ C * p4_a z.im := by
 rcases p4_ah 1 h p4_G fun j hj=>by
  rw[show j=0 by omega,p4_af,Int.cast_zero] with⟨C,hC,b⟩
 exact⟨C,hC,fun z a=>by have:=b z a;rwa[Nat.cast_one,one_mul]at this⟩
private theorem p4_3 : DifferentiableOn ℂ newform11 UpperHalfPlaneSet :=
 (p4_aR.pow 2).mul ((p4_aR.comp (differentiableOn_id.const_mul 11) fun _=>p4_S).pow 2)
open Real in
private theorem p4_aZ : IsWeightTwoCuspForm 11 (trivialCharMod 11) newform11 := by
 refine⟨⟨by omega,rfl,fun a b=> ?_,fun a=> ?_,fun _ h=>if_neg h⟩,p4_3,fun g f z d=> ?_,fun g f=> ?_⟩
 · have e:(a*b).gcd 11=1↔a.gcd 11=1∧b.gcd 11=1:=by
    simp only[←Int.isCoprime_iff_gcd_eq_one,IsCoprime.mul_left_iff]
   simp only[trivialCharMod,Nat.cast_ofNat,e]
   by_cases m:a.gcd 11=1<;>by_cases i:b.gcd 11=1<;>
    simp only[m,i,and_self,and_false,false_and,↓reduceIte,mul_one,mul_zero]
 · have e:(a+11).gcd 11=1↔a.gcd 11=1:=by
    simp only[←Int.isCoprime_iff_gcd_eq_one];exact⟨fun⟨u,v,h⟩=>⟨u,u+v,by linear_combination h⟩,
     fun⟨u,v,h⟩=>⟨u,v-u,by linear_combination h⟩⟩
   change(if(a+11).gcd 11=1 then (1:ℂ) else 0)=if a.gcd 11=1 then 1 else 0;simp only[e]
 · rcases f.2 with⟨c,l⟩
   rw[trivialCharMod,Nat.cast_ofNat,if_pos (Int.isCoprime_iff_gcd_eq_one.mp ⟨g 0 0,-(g 0 1*c),
    by have h:g 0 0*g 1 1-g 0 1*g 1 0=1:=f.1;rw[←h,l];ring1⟩),one_mul]
   exact p4_E f d
 · rcases p4_aY (by norm_num1:(0:ℝ)<1/11) with⟨C,hC,i⟩
   rcases p4_bh f with h0 | ⟨h,r,hh,rfl⟩
   · exact⟨C,2*π,1,hC,two_pi_pos,zero_lt_one,fun z d j=>by
      rw[p4_E h0 d];exact(i z ((by norm_num1:(1/11:ℝ)≤1).trans j)).trans_eq (by rw[p4_a,neg_mul])⟩
   · refine⟨C,2*π/11,1,hC,div_pos two_pi_pos p4_q,zero_lt_one,fun z d j=> ?_⟩
     have e:((z+(r:ℂ))/11).im=z.im/11:=by rw[p4_ak,p4_T]
     rw[p4_aD (p4_o r) (fun _=>p4_E hh) d,p4_bi r d,norm_mul]
     have k:‖-(1/11:ℂ)‖≤1:=by rw[norm_neg,one_div,norm_inv,Complex.norm_ofNat];norm_num1
     refine(mul_le_of_le_one_left (norm_nonneg _) k).trans ?_
     exact(i _ (e.symm▸div_le_div_of_nonneg_right j p4_q.le)).trans_eq
      (by rw[p4_a,e];exact congrArg (C*rexp ·) (by ring1))
private theorem p4_bR {z : ℂ} (h : 0 < z.im) : newform11 (z + 1) = newform11 z := by
 have e:=p4_E (g:=mat2 1 1 0 1) ⟨p4_g rfl,0,rfl⟩ h
 rwa[slashTwo,p4_1,Int.cast_one,p4_b,p4_c,Int.cast_zero,Int.cast_one,zero_mul,zero_add,one_zpow,
  one_mul]at e
open Complex in
private theorem p4_bk {F : ℂ → ℂ} (f : ∀ z, 0 < z.im → F (z + 1) = F z) (k : ℤ) {z : ℂ}
  (a : 0 < z.im) : F (z + k) = F z :=
 have b:∀n:ℕ,∀w,0<w.im→F (w+n)=F w:=fun n=>by
  induction n with
  | zero=>intro w _;rw[Nat.cast_zero,add_zero]
  | succ m d=>
    intro w e;rw[Nat.cast_succ,←add_assoc,f _ (by rwa[add_im,natCast_im,add_zero]),d w e]
 by
 rcases k.eq_nat_or_neg with⟨n,rfl | rfl⟩
 · rw[Int.cast_natCast];exact b n z a
 · rw[Int.cast_neg,Int.cast_natCast];have c:=b n (z+-(n:ℂ)) (by
    rw[add_im,neg_im,natCast_im,neg_zero,add_zero];exact a)
   rw[neg_add_cancel_right]at c;exact c.symm
open Complex Filter in
private theorem p4_bS {F : ℂ → ℂ} (E : DifferentiableOn ℂ F UpperHalfPlaneSet) {a : ℂ}
  (b : 0 < a.im) (m : ∀ z, 0 < z.im → ‖F z‖ ≤ ‖F a‖) {z : ℂ} (l : 0 < z.im) : F z = F a := by
 by_cases c:F a=0
 · exact(norm_le_zero_iff.mp ((m z l).trans (by rw[c,norm_zero]))).trans c.symm
 let f (w:ℂ):=F w/F a-1;by_contra ne;have r:=
  ((E.div_const (F a)).sub (differentiableOn_const 1)).analyticOnNhd p4_uo
 rcases(r a b).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (fun H=>
  ne ((div_eq_one_iff_eq c).mp (sub_eq_zero.mp (r.eqOn_zero_of_preconnected_of_eventuallyEq_zero
   (convex_halfSpace_im_gt 0).isPreconnected b H l)))) with⟨n,g,D,p,q⟩
 have B:n≠0:=fun e=>p (by
  have s:F a/F a-1=_:=q.self_of_nhds;rw[e,pow_zero,one_smul,div_self c,sub_self]at s;exact s.symm)
 set u:=cexp ((-(arg (g a)/n):ℝ)*I);have v:(u^n*g a).re=‖g a‖:=by
  have C:=Nat.cast_ne_zero (R:=ℂ).mpr B
  rw[←exp_nat_mul,show(n:ℂ)*((-(arg (g a)/n):ℝ)*I)=-(arg (g a)*I)by
   rw[ofReal_neg,ofReal_div,ofReal_natCast,←mul_assoc,mul_neg,mul_div_cancel₀ _ C,neg_mul],exp_neg,
   show(cexp (arg (g a)*I))⁻¹ * g a=(‖g a‖:ℂ) from(inv_mul_eq_iff_eq_mul₀
    (exp_ne_zero _)).mpr ((mul_comm _ _).trans (norm_mul_exp_arg_mul_I (g a))).symm,ofReal_re]
 have j:Tendsto (fun t:ℝ=>a+t*u) (nhdsWithin 0 (Set.Ioi 0)) (nhds a):=
  tendsto_nhdsWithin_of_tendsto_nhds (by
   have h:=tendsto_const_nhds (x:=a).add ((continuous_ofReal.tendsto (0:ℝ)).mul_const u)
   rwa[ofReal_zero,zero_mul,add_zero]at h)
 have d:∀ᶠ w in nhds a,f w=(w-a)^n•g w:=q
 have:=nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
 rcases(Filter.Eventually.and (self_mem_nhdsWithin:∀ᶠ t:ℝ in nhdsWithin 0 (Set.Ioi 0),0<t)
  ((j.eventually (p4_uo.mem_nhds b)).and ((j.eventually d).and
   (((continuous_re.tendsto (u^n*g a)).comp (tendsto_const_nhds.mul
    (D.continuousAt.tendsto.comp j))).eventually
    (Ioi_mem_nhds (v.symm▸norm_pos_iff.mpr p)))))).exists with⟨t,A,y,i,k⟩
 dsimp only[Function.comp_apply,f,smul_eq_mul]at i k
 rw[add_sub_cancel_left,mul_pow,mul_assoc,←ofReal_pow]at i
 have G:(F (a+t*u)/F a).re≤1:=(le_abs_self _).trans
  ((abs_re_le_norm _).trans ((norm_div _ _).trans_le
   ((div_le_one (norm_pos_iff.mpr c)).mpr (m _ y))))
 have o:=congrArg re i;rw[sub_re,one_re,re_ofReal_mul]at o
 exact(sub_nonpos.mpr G).not_gt (o.symm▸mul_pos (pow_pos A n) k)
open Finset Complex in
private theorem p4_bT {z : ℂ} (k : 0 < z.im) : ∃ p : ℤ × ℤ, p ≠ (0, 0) ∧ ∀ q : ℤ × ℤ, q ≠ (0, 0) →
   ‖(p.1 : ℂ) * z + p.2‖ ≤ ‖(q.1 : ℂ) * z + q.2‖ :=
 let a:= ⌈1/z.im⌉₊
 let d:= ⌈1+(a:ℝ)* |z.re|⌉₊
 let n:=(Icc (-(a:ℤ)) a×ˢ Icc (-(d:ℤ)) d).filter fun p:ℤ×ℤ=>p≠(0,0)∧‖(p.1:ℂ)*z+p.2‖≤1
 have i:∀q:ℤ×ℤ,q≠(0,0)→‖(q.1:ℂ)*z+q.2‖≤1→q∈n:=fun q c b=>by
  have j:=abs_im_le_norm ((q.1:ℂ)*z+q.2);rw[add_im,mul_im,intCast_re,intCast_im,zero_mul,add_zero,
   intCast_im,add_zero,abs_mul,abs_of_pos k]at j
  have m : |(q.1:ℝ)| ≤ a:=((le_div_iff₀ k).mpr (j.trans b)).trans (Nat.le_ceil _)
  have f:=(abs_re_le_norm ((q.1:ℂ)*z+q.2)).trans b
  rw[add_re,mul_re,intCast_re,intCast_im,zero_mul,sub_zero,intCast_re]at f
  have e:=abs_add_le ((q.1:ℝ)*z.re+q.2) (-((q.1:ℝ)*z.re))
  rw[add_neg_cancel_comm,abs_neg,abs_mul]at e;have u : |(q.2:ℝ)| ≤ d:=
   (e.trans (add_le_add f (mul_le_mul_of_nonneg_right m (abs_nonneg z.re)))).trans (Nat.le_ceil _)
  rcases abs_le.mp m with⟨y,x⟩;rcases abs_le.mp u with⟨w,v⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast y,by exact_mod_cast x⟩,
   mem_Icc.mpr ⟨by exact_mod_cast w,by exact_mod_cast v⟩⟩,c,b⟩
 let ⟨p,t,s⟩:=exists_min_image n (fun p:ℤ×ℤ=>‖(p.1:ℂ)*z+p.2‖)
  ⟨(0,1),i (0,1) (fun h=>one_ne_zero (Prod.mk.inj h).2)
   (by rw[Int.cast_zero,zero_mul,zero_add,Int.cast_one,norm_one])⟩
 let ⟨r,o⟩:=(mem_filter.mp t).2
 ⟨p,r,fun q c=>match le_or_gt ‖(q.1:ℂ)*z+q.2‖ 1 with
  | Or.inl l=>s q (i q c l) | Or.inr g=>o.trans g.le⟩
open Complex in
private theorem p4_bl {z : ℂ} (f : 0 < z.im) :
  (∃ g v, InGamma0 11 g ∧ 1 / 2 ≤ v.im ∧ z = moebiusAct g v) ∨
   ∃ g r v, InGamma0 11 g ∧ 1 / 2 ≤ v.im ∧ z = moebiusAct g (moebiusAct (mat2 0 (-1) 1 r) v) :=
 let ⟨p,C,D⟩:=p4_bT f
 let k:=p.1.gcd p.2
 let c:=p.1/(k:ℤ)
 let d:=p.2/(k:ℤ)
 have n:0<k:=Nat.pos_of_ne_zero fun h=>
  C (Prod.ext (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2)
 have t:p.1=k*c:=(Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
 have s:p.2=k*d:=(Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
 let a:=mat2 (c.gcdB d) (-c.gcdA d) c d
 by
 have l:IsSL2Z a:=p4_g (by
  have q:((k:ℤ)*c).gcd ((k:ℤ)*d)=k:=by rw[←t,←s]
  rw[Int.gcd_mul_left,Int.natAbs_natCast]at q
  have u:=Int.gcd_eq_gcd_ab c d;rw[(Nat.mul_eq_left n.ne').mp q,Nat.cast_one]at u
  linear_combination -u)
 let m:ℤ:= ⌊(moebiusAct a z).re+1/2⌋
 set A:=mat2 1 (-m) 0 1*a
 have b:IsSL2Z A:=p4_s (p4_bb (-m)) l
 set v:=moebiusAct A z
 have o:=p4_N (p4_l b) f
 have w : |v.re| ≤ 1/2:=by
  have y:v.re=(moebiusAct a z).re-m:=by
   change(moebiusAct (mat2 1 (-m) 0 1*a) z).re=_
   rw[←p4_ab _ (p4_l l) f,p4_1,Int.cast_neg,add_re,neg_re,intCast_re,sub_eq_add_neg]
  rw[y,abs_le];have f1:=Int.floor_le ((moebiusAct a z).re+1/2)
  have f2:=Int.lt_floor_add_one ((moebiusAct a z).re+1/2);exact⟨by linarith,by linarith⟩
 have x:1≤‖v‖:=by
  dsimp only[v];rw[moebiusAct,norm_div,one_le_div (norm_pos_iff.mpr (p4_I (p4_l b) f))]
  have H:(A 1 0:ℂ)*z+A 1 1=(c:ℂ)*z+d:=by
   simp only[A,a,p4_i,p4_e,p4_b,p4_c,zero_mul,one_mul,zero_add]
  rw[H]
  refine(show‖(c:ℂ)*z+d‖≤‖(p.1:ℂ)*z+p.2‖ by
   rw[t,s,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
    show(k:ℂ)*c*z+k*d=k*(c*z+d)by ring1,norm_mul,norm_natCast]
   exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr n)).trans
   (D (A 0 0,A 0 1) fun h=>by
    have e:p4_j A=1:=b;rw[p4_j,(Prod.mk.inj h).1,(Prod.mk.inj h).2]at e;omega)
 have j:1/2≤v.im:=
  have G:1≤v.re^2+v.im^2:=by
   rw[sq,sq,←normSq_apply,←Complex.sq_norm];exact one_le_pow₀ x
  have B:v.re^2≤(1/2:ℝ)^2:=sq_le_sq.mpr ((abs_of_pos p4_6).symm▸w)
  have E:(1/2:ℝ)^2≤v.im^2:=
   (show(1/2:ℝ)^2≤1-(1/2:ℝ)^2 by
    have:1-(1/2:ℝ)^2-(1/2:ℝ)^2=1/2:=by norm_num1
    exact sub_nonneg.mp (this.symm▸p4_6.le)).trans
    ((sub_le_sub_left B 1).trans (sub_le_iff_le_add'.mpr G))
  le_of_not_gt fun F=>E.not_gt (sq_lt_sq.mpr (by rw[abs_of_pos o,abs_of_pos p4_6];exact F))
 have i:z=moebiusAct (p4_y A) v:=by rw[p4_ab _ (p4_l b) f,p4_an b,p4_be]
 rcases p4_bh (p4_ag b) with hg | ⟨h,r,hh,e⟩
 exacts[Or.inl ⟨_,v,hg,j,i⟩,Or.inr ⟨h,r,v,hh,j,by rw[i,e,←p4_ab h (p4_l (p4_o r)) o]⟩]
private theorem p4_bm {z : ℂ} (h : 0 < z.im) : newform11 z ≠ 0 :=
 mul_ne_zero (pow_ne_zero 2 (p4_az h)) (pow_ne_zero 2 (p4_az (p4_S h)))
open Complex Real Filter Finset in
private theorem p4_bn : ∃ c : ℝ, 0 < c ∧ (∀ z, 1 / 22 ≤ z.im → c * p4_a z.im ≤ ‖newform11 z‖) ∧
   ∀ z, 1 / 22 ≤ z.im → c ^ 6 * p4_a z.im ≤ ‖dedekindEta z‖ ^ 24 :=
 let r:=p4_a (1/22)
 have i:0≤r:=exp_nonneg _
 have h:r<1:=p4_aO p4_X
 have g:‖(r:ℂ)‖<1:=by rwa[norm_real,Real.norm_of_nonneg i]
 let a:=‖∏' n:ℕ,(1-(r:ℂ)^(n+1))‖
 have e:0<a:=norm_pos_iff.mpr (p4_aa g).2
 have f:∀z,1/22≤z.im→a≤‖∏' n:ℕ,(1-p4_m z^(n+1))‖:=fun z k=>by
  have j:‖p4_m z‖≤r:=(p4_Y z).trans_le (p4_av k)
  refine le_of_tendsto_of_tendsto
   ((continuous_norm.tendsto _).comp (p4_aa g).1.hasProd.tendsto_prod_nat)
   ((continuous_norm.tendsto _).comp (p4_aa (j.trans_lt h)).1.hasProd.tendsto_prod_nat)
   (Eventually.of_forall fun N=> ?_)
  simp only[Function.comp_apply,Complex.norm_prod];induction N with | zero => rfl | succ n u =>
  rw[prod_range_succ,prod_range_succ];refine mul_le_mul u ?_ (norm_nonneg _) (by positivity)
  rw[show(1:ℂ)-(r:ℂ)^(n+1)=((1-r^(n+1):ℝ):ℂ)by
   push_cast;rfl,norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ i h.le))]
  have b:=norm_sub_norm_le (1:ℂ) (p4_m z^(n+1));rw[norm_one,norm_pow]at b
  exact(sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) j (n+1)) 1).trans b
 by
 refine⟨a^4,pow_pos e 4,fun w d=> ?_,fun w d=>by
  rw[dedekindEta,p4_J,norm_mul,mul_pow,show‖cexp (π*I*w/12)‖^24=p4_a w.im by
   rw[←p4_Y,p4_m,←norm_pow,←Complex.exp_nat_mul,Nat.cast_ofNat];exact congrArg norm (congrArg cexp
    (by ring1)),
   ←pow_mul,mul_comm (p4_a w.im)];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ e.le (f w d)
    24) (exp_nonneg _)⟩
 have l:‖cexp (π*I*w/12)‖^2*‖cexp (π*I*(11*w)/12)‖^2=p4_a w.im:=by
  rw[←p4_Y,p4_m,←norm_pow,←norm_pow,←norm_mul,←Complex.exp_nat_mul,←Complex.exp_nat_mul,
   ←Complex.exp_add,Nat.cast_ofNat]
  exact congrArg norm (congrArg cexp (by ring1))
 rw[newform11,dedekindEta,dedekindEta,p4_J,p4_J,norm_mul,norm_pow,norm_pow,norm_mul,norm_mul,
  mul_pow,mul_pow,show ∀x y u v:ℝ,x*y*(u*v)=y*v*(x*u) from fun _ _ _ _=>by ring1,
  l,show a^4=a^2*a^2 by ring1]
 have V:1/22≤((11:ℂ)*w).im:=by
  rw[p4_as];exact(le_mul_of_one_le_left p4_X.le (by norm_num1)).trans
   (mul_le_mul_of_nonneg_left d p4_q.le)
 exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ e.le (f w d) 2)
  (pow_le_pow_left₀ e.le (f _ V) 2) (sq_nonneg _) (sq_nonneg _)) (exp_nonneg _)
open Complex Real Set Filter in
private theorem p4_bo {Q : ℂ → ℂ} (q : DifferentiableOn ℂ Q UpperHalfPlaneSet)
  (b : ∀ g, InGamma0 11 g → ∀ z, 0 < z.im → Q (moebiusAct g z) = Q z) {K : ℝ} (hK : 0 < K)
  (E : ∀ z, 1 / 22 ≤ z.im → ‖Q z‖ ≤ K * p4_a z.im)
  (h2 : ∀ u, 1 / 22 ≤ u.im → ‖Q (-1 / (11 * u))‖ ≤ K * p4_a u.im)
  {z : ℂ} (W : 0 < z.im) : Q z = 0 :=
 not_not.mp fun A=>
 let i:=‖Q z‖/2
 have s:=half_pos (norm_pos_iff.mpr A)
 have m:∀{u:ℂ},0<u.im→0<(-1/(11*u)).im:=fun h=>p4_aN (p4_S h)
 have T:∀w,0<w.im→Q (w+1)=Q w:=fun w h=>by
  have e:=b (mat2 1 1 0 1) ⟨p4_g rfl,0,rfl⟩ w h;rwa[p4_1,Int.cast_one]at e
 have S:∀u,0<u.im→Q (-1/(11*(u+1)))=Q (-1/(11*u)):=fun u h=>by
  rw[←b (mat2 1 0 (-11) 1) ⟨p4_g rfl,-1,rfl⟩ _ (m h)];have x:=mul_ne_zero p4_F (p4_C h)
  refine congrArg Q ?_
  simp only[moebiusAct,p4_e,p4_f,p4_b,p4_c];push_cast;simp only[one_mul,add_zero]
  have J :-1/(11*u)*(11*u)=(-1:ℂ):=div_mul_cancel₀ _ x
  rw[eq_comm,←mul_div_mul_right _ _ x,J,add_mul,one_mul,mul_assoc (-11:ℂ),J,
   show(-11:ℂ)*-1+11*u=11*(u+1)by ring1]
 let ⟨Y,Y1,Yb⟩:=((eventually_ge_atTop (1:ℝ)).and ((p4_aw K).eventually (gt_mem_nhds s))).exists
 let R:Set ℂ:=Icc 0 1×ℂ Icc (1/22) Y
 have f:∀{w},w∈R→0<w.im:=fun h=>p4_X.trans_le h.2.1
 have M:R.Nonempty:=⟨I,⟨I_re▸le_rfl,I_re▸zero_le_one⟩,I_im▸(by norm_num1:(1/22:ℝ)≤1),I_im▸Y1⟩
 have L:IsCompact R:=isCompact_Icc.reProdIm isCompact_Icc
 let ⟨j,n,V⟩:=L.exists_isMaxOn M (q.continuousOn.mono fun _=>f).norm
 let ⟨l,o,U⟩:=L.exists_isMaxOn M ((q.continuousOn.comp
  (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
   fun _ h=>mul_ne_zero p4_F (p4_C (f h)))
  fun _ h=>m (f h)).norm)
 let a:=if‖Q (-1/(11*l))‖≤‖Q j‖ then j else -1/(11*l)
 have O:0<a.im:=by dsimp only[a];split_ifs;exacts[f n,m (f o)]
 have t:‖Q j‖≤‖Q a‖∧‖Q (-1/(11*l))‖≤‖Q a‖:=by
  dsimp only[a];split_ifs with h;exacts[⟨le_rfl,h⟩,⟨(not_le.mp h).le,le_rfl⟩]
 by
 have y:∀F:ℂ→ℂ,(∀w,0<w.im→F (w+1)=F w)→(∀w,1/22≤w.im→‖F w‖≤K*p4_a w.im)→
   (∀w∈R,‖F w‖≤‖Q a‖)→∀w,1/22≤w.im→‖F w‖≤max ‖Q a‖ i:=
  fun F fp fb fR w hy=>by
   rcases le_or_gt w.im Y with Z | p
   · rw[←p4_bk fp (-⌊w.re⌋) (p4_X.trans_le hy)];have d:(w+((-⌊w.re⌋ : ℤ):ℂ)).re=w.re - ⌊w.re⌋ := by
      rw[add_re,Int.cast_neg,neg_re,intCast_re,sub_eq_add_neg]
     have B:(w+((-⌊w.re⌋ : ℤ):ℂ)).im=w.im:=p4_T w _
     exact le_max_of_le_left (fR _ ⟨⟨d.symm▸Int.fract_nonneg w.re,
      d.symm▸(Int.fract_lt_one w.re).le⟩,B.symm▸hy,B.symm▸Z⟩)
   · exact le_max_of_le_right
      (((fb w hy).trans (mul_le_mul_of_nonneg_left (p4_av p.le) hK.le)).trans Yb.le)
 have D:∀w,0<w.im→‖Q w‖≤max ‖Q a‖ i:=fun w X=>by
  rcases p4_bl X with⟨g,v,p,c,rfl⟩ | ⟨h,r,v,hh,c,rfl⟩
  · have k:=p4_6.trans_le c
    rw[b g p v k];exact y Q T E (fun _ h=>(V h).trans t.1) v ((by norm_num1:(1/22:ℝ)≤1/2).trans c)
  · have k:=p4_6.trans_le c
    rw[b h hh _ (p4_N (p4_l (p4_o r)) k),show moebiusAct (mat2 0 (-1) 1 r) v=-1/(11*((v+r)/11))by
      simp only[moebiusAct,p4_e,p4_f,p4_b,p4_c];push_cast;simp
       only[zero_mul,zero_add,one_mul,mul_div_cancel₀ _ (by norm_num1:(11:ℂ)≠0)]]
    have P:1/22≤((v+(r:ℂ))/11).im:=by
     rw[p4_ak,p4_T,(by norm_num1:(1/22:ℝ)=(1/2)/11)];exact div_le_div_of_nonneg_right c p4_q.le
    exact y _ S h2 (fun _ h=>(U h).trans t.2) _ P
 have G:i<‖Q z‖:=half_lt_self (norm_pos_iff.mpr A)
 have H:i<‖Q a‖:=(le_max_iff.mp (D z W)).elim G.trans_le fun h=>(G.not_ge h).elim
 have N:=zero_lt_one.trans_le Y1
 have C:=E ((Y:ℂ)*I) ((p4_x Y).symm▸((by norm_num1:(1/22:ℝ)≤1).trans Y1))
 rw[p4_bS q O (fun w h=>(D w h).trans (max_eq_left H.le).le) (p4_8 N),p4_x]at C
 exact(C.trans_lt Yb).not_ge H.le
open Real in
private theorem p4_bU (y : ℝ) : p4_a ((2 : ℕ) * y) = p4_a y * p4_a y := by
 simp only[p4_a,←exp_add,Nat.cast_ofNat];exact congrArg rexp (by ring1)
open Real in
private theorem p4_bp {d a} (E : DifferentiableOn ℂ d UpperHalfPlaneSet)
  (D : HasFourierExpansion d a) (B : ∀ g, InGamma0 11 g → ∀ z, 0 < z.im → slashTwo d g z = d z)
  (a0 : a 0 = 0) (a1 : a 1 = 0)
  (A : ∀ u, 0 < u.im → ∃ v : ℂ, u.im ≤ v.im ∧ ‖u ^ (-2 : ℤ) * d (-1 / (11 * u))‖ ≤ 121 * ‖d v‖)
  {z : ℂ} (x : 0 < z.im) : d z = 0 :=
 let ⟨C,hC,Cb⟩:=p4_ah 2 p4_X D fun j h=>by
  rcases(show j=0∨j=1 by omega) with rfl | rfl<;>assumption
 let ⟨c,i,f,_⟩:=p4_bn
 let L:=11*C/c
 have m:=div_pos (mul_pos p4_q hC) i
 have t:L*c=11*C:=div_mul_cancel₀ _ i.ne'
 have q:∀w,1/22≤w.im→‖d w‖≤C*(p4_a w.im*p4_a w.im):=
  fun w h=>(Cb w h).trans_eq (congrArg (C* ·) (p4_bU w.im))
 by
 refine(div_eq_zero_iff.mp (p4_bo (Q:=fun w=>d w/newform11 w) (E.div p4_3 fun _=>p4_bm)
  (fun g l w h=>by
   rw[←B g l w h,←p4_E l h,slashTwo,slashTwo,
    mul_div_mul_left _ _ (zpow_ne_zero _ (p4_I (p4_l l.1) h))])
  m
  (fun w b=>(norm_div _ _).trans_le ((div_le_iff₀
   ((mul_pos i (exp_pos _)).trans_le (f w b))).mpr ((q w b).trans
   ((show C*(p4_a w.im*p4_a w.im)≤L*p4_a w.im*(c*p4_a w.im)by
    have n:0≤10*C*(p4_a w.im*p4_a w.im):=
     mul_nonneg (mul_nonneg (by norm_num1) hC.le) (mul_self_nonneg _)
    refine sub_nonneg.mp ((show L*p4_a w.im*(c*p4_a w.im)-C*(p4_a w.im*p4_a w.im)=
     10*C*(p4_a w.im*p4_a w.im)by linear_combination p4_a w.im*p4_a w.im*t).symm▸n)
    ).trans (mul_le_mul_of_nonneg_left (f w b) (mul_nonneg m.le (exp_nonneg _)))))))
  (fun u b=>
   have k:=p4_X.trans_le b
   let ⟨v,o,y⟩:=A u k
   have p:=p4_C k
   have r:=p4_av o
   have s:0≤p4_a u.im:=exp_nonneg _
   by
   rw[p4_P k,show d (-1/(11*u))=u^2*(u^(-2:ℤ)*d (-1/(11*u)))by
    rw[←mul_assoc,mul_comm (u^2),p4_U p,one_mul],
    show -11*u^2*newform11 u=u^2*(-11*newform11 u)by ring1,
    mul_div_mul_left _ _ (pow_ne_zero 2 p),norm_div,norm_mul
     (-11:ℂ),(by rw[norm_neg,Complex.norm_ofNat]:‖(-11:ℂ)‖=11),
    div_le_iff₀ (mul_pos p4_q ((mul_pos i (exp_pos _)).trans_le (f u b)))]
   have e:(0:ℝ)≤121:=(by norm_num1:(121:ℝ)=11*11)▸mul_nonneg p4_q.le p4_q.le
   refine(y.trans (mul_le_mul_of_nonneg_left ((q v (b.trans o)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul r r (exp_nonneg _) s) hC.le)) e)).trans ?_
   rw[show 121*(C*(p4_a u.im*p4_a u.im))=L*p4_a u.im*(11*(c*p4_a u.im))by
    linear_combination -11*p4_a u.im*p4_a u.im*t]
   exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (f u b) p4_q.le)
    (mul_nonneg m.le s)) x)).resolve_right (p4_bm x)
private theorem p4_ac : newform11Coeff 1 = 1 ∧ newform11Coeff 2 = -2 ∧ newform11Coeff 3 = -1 ∧
  newform11Coeff 4 = 2 ∧ newform11Coeff 5 = 1 ∧ newform11Coeff 6 = 2 ∧ newform11Coeff 7 = -2 ∧
  newform11Coeff 11 = 1 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
open Complex Real Finset in
private theorem p4_bV {q : ℕ} (a : 0 < q) (m : ℕ) :
  (∑ j ∈ range q, cexp (2 * π * I * m * j / q)) = if q ∣ m then (q : ℂ) else 0 := by
 set w:=cexp (2*π*I*m/q)
 rw[sum_congr rfl fun j _=>show _=w^j by rw[←Complex.exp_nat_mul];exact congrArg cexp (by ring1)]
 split_ifs with hd
 · rcases hd with⟨k,rfl⟩;have c:w=1:=by
    rw[show w=cexp (k*(2*π*I)) from congrArg cexp (by
     rw[Nat.cast_mul,show 2*(π:ℂ)*I*(q*k)=q*(k*(2*π*I))by ring1,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr a.ne')]),
     Complex.exp_nat_mul,exp_two_pi_mul_I,one_pow]
   simp only[c,one_pow,sum_const,card_range,nsmul_one]
 · rw[geom_sum_eq fun e=>hd (by
    rcases Complex.exp_eq_one_iff.mp e with⟨k,b⟩
    have:(m:ℂ)=k*q:=(div_eq_iff (Nat.cast_ne_zero.mpr a.ne')).mp
     (mul_left_cancel₀ p4_a4 (by rw[mul_div_assoc]at b;linear_combination b))
    have d:(m:ℤ)=q*k:=by rw[mul_comm]at this;exact_mod_cast this
    exact Int.natCast_dvd_natCast.mp ⟨k,d⟩),←Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr a.ne'),
    show 2*(π:ℂ)*I*m=m*(2*π*I)by ring1,Complex.exp_nat_mul,exp_two_pi_mul_I,
    one_pow,sub_self,zero_div]
open Complex Real Filter Finset in
private theorem p4_a0 {a : ℕ → ℂ} (g : HasFourierExpansion (fun _ => 0) a) (n : ℕ) : a n = 0 := by
 induction n using Nat.strong_induction_on with | h N ih=>
  rcases p4_ah (N+1) zero_lt_one (f:=fun z=> -a N*p4_m z^N) (a:=fun k=>if k<N+1 then 0 else a k)
   (fun z d=>by
    have c:=(hasSum_nat_add_iff' (N+1)).mpr (g z d);rw[sum_range_succ,sum_eq_zero fun k h=>by
     rw[ih k (mem_range.mp h),zero_mul],zero_add,zero_sub,←neg_mul,p4_9]at c
    refine(hasSum_nat_add_iff' (N+1)).mp ?_
    rw[sum_eq_zero fun k h=>by
     dsimp only;rw[if_pos (mem_range.mp h),zero_mul],sub_zero]
    exact c.congr_fun fun m=>by dsimp only;rw[if_neg (by omega)])
   (fun _ h=>if_pos h) with⟨C,_,Cb⟩
  refine norm_le_zero_iff.mp (ge_of_tendsto (p4_aw C) ?_)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y e
  have b:=mul_le_mul_of_nonneg_right (Cb (y*I) ((p4_x y).symm▸e)) (exp_nonneg (2*π*N*y))
  simp only[norm_mul,norm_neg,norm_pow,p4_Y,p4_x,p4_a,mul_assoc,←Real.exp_nat_mul,← Real.exp_add,
   Nat.cast_add,Nat.cast_one]at b
  simp only[←mul_assoc]at b;rwa[show(N:ℝ)*-2*π*y+2*π*N*y=0 by ring1,Real.exp_zero,mul_one,
   show -2*π*((N:ℝ)+1)*y+2*π*N*y=-2*π*y by ring1]at b
private def p4_a1 {q} (hq : Nat.Prime q) {x : ℤ} (hx : ¬ (q : ℤ) ∣ x) (y : ℤ) :
  {k : Fin q // ∃ t : ℤ, y = x * k.1 + q * t} := by
 have qp:(0:ℤ)<q:=Nat.cast_pos.mpr hq.pos;set r:=x.gcdA q*y % q
 have r0:=Int.emod_nonneg (x.gcdA q*y) qp.ne';have:=Int.emod_lt_of_pos (x.gcdA q*y) qp
 refine⟨⟨r.toNat,by omega⟩,x.gcdB q*y+x*(x.gcdA q*y/q),?_⟩
 have ab:=Int.gcd_eq_gcd_ab x q;rw[p4_aE hq hx,Nat.cast_one]at ab;rw[Int.toNat_of_nonneg r0]
 linear_combination y*ab-x*Int.mul_ediv_add_emod (x.gcdA q*y) q
private def p4_k (q : ℕ) : Option (Fin q) → Matrix (Fin 2) (Fin 2) ℤ
  | none => mat2 q 0 0 1 | some j => mat2 1 j.1 0 q
private noncomputable def p4_L (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : ℂ :=
 (p4_j A:ℂ)*((A 1 0:ℂ)*z+A 1 1)^(-2:ℤ)*newform11 (moebiusAct A z)
private theorem p4_bW {q} (p : Nat.Prime q) {h} (m : IsSL2Z h)
  {c d : Option (Fin q)} (f : h * p4_k q c = p4_k q d) : c = d :=
 have e:h 0 0*h 1 1-h 0 1*h 1 0=1:=m
 have g:=(p4_i h (p4_k q c) 0 1).symm.trans (congrFun (congrFun f 0) 1)
 have b:=(p4_i h (p4_k q c) 1 0).symm.trans (congrFun (congrFun f 1) 0)
 have a:=(p4_i h (p4_k q c) 1 1).symm.trans (congrFun (congrFun f 1) 1)
 have:=p.two_le
 have i:(q:ℤ)≠0:=by omega
 have j:∀x:ℤ,x*q≠1:=fun x o=>
  absurd (Int.le_of_dvd zero_lt_one (⟨x,((mul_comm (q:ℤ) x).trans o).symm⟩:(q:ℤ)∣1)) (by omega)
 by
 cases c with
 | none=>
   cases d with
   | none=>rfl
   | some k=>
     simp only[p4_k,p4_e,p4_f,p4_b,p4_c,mul_zero,mul_one,add_zero,zero_add]at b a
     have l:h 1 0=0:=(mul_eq_zero.mp b).resolve_right i
     rw[l,a,mul_zero,sub_zero]at e;exact(j _ e).elim
 | some n=>
   cases d with
   | none=>
     simp only[p4_k,p4_e,p4_f,p4_b,p4_c,mul_zero,mul_one,add_zero]at b a
     rw[b,zero_mul,zero_add]at a;exact(j _ a).elim
   | some k=>
     simp only[p4_k,p4_e,p4_f,p4_b,p4_c,mul_zero,mul_one,add_zero]at g b a
     rw[b,zero_mul,zero_add]at a;have s:h 1 1=1:=mul_right_cancel₀ i (a.trans (one_mul _).symm)
     rw[b,s,mul_one,mul_zero,sub_zero]at e;rw[e,one_mul]at g
     have:=n.2;have:=k.2
     have t:h 0 1=0:=by
      rcases lt_trichotomy (h 0 1) 0 with hn | r | hp
      · have:=Int.mul_le_mul_of_nonneg_right (by omega:h 0 1≤-1) (by omega:(0:ℤ)≤q);omega
      · exact r
      · have:=Int.mul_le_mul_of_nonneg_right (show 1≤h 0 1 by omega) (show(0:ℤ)≤q by omega);omega
     rw[t,zero_mul,add_zero]at g;exact congrArg some (Fin.ext (by omega))
private theorem p4_bq {q} (t : Nat.Prime q) {ι : Type*} [Fintype ι] (f : ι → Option (Fin q))
  (F : Function.Injective f) {g} (d : InGamma0 11 g) (s : ι → ι)
  (hs : ∀ i, ∃ h, InGamma0 11 h ∧ p4_k q (f i) * g = h * p4_k q (f (s i))) {z : ℂ} (c : 0 < z.im) :
  slashTwo (fun w => ∑ i, p4_L (p4_k q (f i)) w) g z = ∑ i, p4_L (p4_k q (f i)) z := by
 have v:∀o,0<p4_j (p4_k q o):=fun o=>by
  have:=t.pos;cases o<;>(simp only[p4_k,p4_j,p4_e,p4_f,p4_b,p4_c];omega)
 have l:∀A B,0<p4_j B→∀w,0<w.im→p4_L (A*B) w=
   (p4_j B:ℂ)*((B 1 0:ℂ)*w+B 1 1)^(-2:ℤ)*p4_L A (moebiusAct B w):=
  fun A B hB w hw=>by
   dsimp only[p4_L];rw[p4_bc,Int.cast_mul,p4_ab A hB hw,←p4_ao A hB hw 1,mul_zpow];ring1
 have D:Function.Injective s:=fun r p e=>F (by
  rcases hs r with⟨G,m,n⟩;rcases hs p with⟨a,b,C⟩;rw[e]at n
  refine p4_bW t (p4_s b.1 (p4_ag m.1)) ?_
  have y:p4_y G*p4_k q (f r)*g=p4_y a*p4_k q (f p)*g:=by
   simp only[mul_assoc,n,C,←mul_assoc (p4_y _),p4_an m.1,p4_an b.1,p4_bd]
  have x:=congrArg (fun X=>a*X*p4_y g) y
  simpa only[mul_assoc,p4_aA d.1,p4_aB,←mul_assoc a (p4_y a),p4_aA b.1,p4_bd] using x)
 dsimp only[slashTwo]
 rw[Finset.mul_sum,←Fintype.sum_bijective s (Finite.injective_iff_bijective.mp D) _
  (fun k=>p4_L (p4_k q (f k)) z) fun _=>rfl]
 refine Finset.sum_congr rfl fun i _=> ?_
 rcases hs i with⟨h,u,E⟩
 have j:=(l (p4_k q (f i)) g (p4_l d.1) z c).symm
 rw[show p4_j g=1 from d.1,Int.cast_one,one_mul]at j
 rw[j,E,l h _ (v _) z c,p4_L,show p4_j h=1 from u.1,Int.cast_one,one_mul,← slashTwo,
  p4_E u (p4_N (v _) c)];rfl
private def p4_br {q} (hq : Nat.Prime q) {g} (hg : InGamma0 11 g)
  (j : Fin q) (ha : ¬ (q : ℤ) ∣ (g 0 0 + j.1 * g 1 0)) :
  {k : Fin q // ∃ h, InGamma0 11 h ∧ p4_k q (some j) * g = h * p4_k q (some k)} :=
 let⟨k,hk⟩:=p4_a1 hq ha (g 0 1+j.1*g 1 1)
 ⟨k,by
  rcases hk with⟨b,hb⟩;have hd:g 0 0*g 1 1-g 0 1*g 1 0=1:=hg.1
  refine⟨mat2 (g 0 0+j.1*g 1 0) b (q*g 1 0) (g 1 1-g 1 0*k.1),
   ⟨p4_g (by linear_combination hd+g 1 0*hb),dvd_mul_of_dvd_right hg.2 _⟩,?_⟩
  refine p4_H ?_ ?_ ?_ ?_<;>simp only[p4_k,p4_i,p4_e,p4_f,p4_b,p4_c]
  exacts[by ring1,by rw[one_mul,hb];ring1,by ring1,by ring1]⟩
private noncomputable def p4_B (q : ℕ) (z : ℂ) : ℂ :=
 (q:ℂ)⁻¹ * ∑j∈Finset.range q,newform11 ((z+j)/q)
private noncomputable def p4_v (q : ℕ) (z : ℂ) : ℂ := (q:ℂ)*newform11 (q*z)+p4_B q z
private theorem p4_bs {q : ℕ} (b : 0 < q) (z : ℂ) :
  p4_B q z = ∑ j : Fin q, p4_L (p4_k q (some j)) z := by
 have a:(q:ℂ)≠0:=Nat.cast_ne_zero.mpr b.ne';rw[p4_B,Finset.mul_sum,←Fin.sum_univ_eq_sum_range]
 refine Finset.sum_congr rfl fun j _=> ?_
 simp only[p4_k,p4_L,p4_j,moebiusAct,p4_e,p4_f,p4_b,p4_c,p4_ae,Int.cast_one,Int.cast_zero,
  Int.cast_natCast,one_mul,mul_zero,zero_mul,sub_zero,zero_add,sq (q:ℂ),
  mul_inv,mul_inv_cancel_left₀ a]
private theorem p4_aG {q : ℕ} (b : 0 < q) {z : ℂ} (a : 0 < z.im) (j : ℕ) :
  0 < ((z + (j : ℂ)) / q).im := by
 rw[p4_a5,Complex.add_im,Complex.natCast_im,add_zero];exact div_pos a (Nat.cast_pos.mpr b)
private theorem p4_bt {q : ℕ} (hq : 0 < q) : DifferentiableOn ℂ (p4_B q) UpperHalfPlaneSet :=
 (DifferentiableOn.fun_sum fun j _=>p4_3.comp ((differentiableOn_id.add_const _).div_const _)
  fun _ h=>p4_aG hq h j).const_mul _
open Complex Real Finset in
private theorem p4_bu {q : ℕ} (hq : 0 < q) :
  HasFourierExpansion (p4_B q) (fun n => (newform11Coeff (q * n) : ℂ)) := fun z hz => by
 have q0:(q:ℂ)≠0:=Nat.cast_ne_zero.mpr hq.ne';have hs:HasSum (fun m=>
   if q∣m then (newform11Coeff m:ℂ)*cexp (2*π*I*m*z/q) else 0) (p4_B q z):=
  (((hasSum_sum fun j (_:j∈range q)=>p4_G _ (p4_aG hq hz j)).mul_left (q:ℂ)⁻¹).congr_fun fun m=>by
   rw[show(∑j∈range q,(newform11Coeff m:ℂ)*cexp (2*π*I*m*((z+j)/q)))=
    newform11Coeff m*cexp (2*π*I*m*z/q)*∑j∈range q,cexp (2*π*I*m*j/q)by
    rw[mul_sum];exact sum_congr rfl fun _ _=>by
     rw[mul_assoc (newform11Coeff m:ℂ),←Complex.exp_add]
     exact congrArg (_*cexp ·) (by ring1),p4_bV hq m]
   split_ifs
   exacts[by rw[mul_comm _ (q:ℂ),inv_mul_cancel_left₀ q0],by rw[mul_zero,mul_zero]])
 exact((Function.Injective.hasSum_iff (mul_right_injective₀ hq.ne') fun m hm=>
  if_neg fun⟨n,e⟩=>hm ⟨n,e.symm⟩).mpr hs).congr_fun fun n=>by
  dsimp only[Function.comp_apply];rw[if_pos (dvd_mul_right q n)]
  refine congrArg (_*cexp ·) ?_
  rw[Nat.cast_mul,show 2*(π:ℂ)*I*(q*n)*z=q*(2*π*I*n*z)by ring1,mul_div_cancel_left₀ _ q0]
open Complex Real in
private theorem p4_bv {q : ℕ} (hq : 0 < q) : HasFourierExpansion (p4_v q) (fun n =>
  (newform11Coeff (q * n) : ℂ) + if q ∣ n then (q : ℂ) * newform11Coeff (n / q) else 0) :=
 fun z hz => by
 rw [p4_v, add_comm];exact ((p4_bu hq z hz).add ((Function.Injective.hasSum_iff (f := fun n =>
   (if q ∣ n then (q : ℂ) * newform11Coeff (n / q) else 0) * cexp (2 * π * I * n * z))
  (mul_right_injective₀ hq.ne') fun _ h => by
   rw [if_neg fun ⟨m, e⟩ => h ⟨m, e.symm⟩, zero_mul]).mp
  (((p4_G _ (p4_aM hq hz)).mul_left (q : ℂ)).congr_fun fun m => by
   simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hq,
    Nat.cast_mul, mul_assoc]; rw [mul_left_comm (m : ℂ) (q : ℂ)]))).congr_fun
  fun _ => add_mul _ _ _
private theorem p4_bw {q} (hq : Nat.Prime q) (ne : q ≠ 11) : IsCoprime (11 : ℤ) q :=
 Int.isCoprime_iff_gcd_eq_one.mpr (p4_aE hq fun d=>
  ne ((Nat.prime_dvd_prime_iff_eq hq p4_7).mp (Int.natCast_dvd_natCast.mp d)))
private theorem p4_bX {q} (f : Nat.Prime q) (o : q ≠ 11) {g}
  (b : InGamma0 11 g) {z : ℂ} (p : 0 < z.im) : slashTwo (p4_v q) g z = p4_v q z :=
 have n:∀w,p4_v q w=∑i:Option (Fin q),p4_L (p4_k q i) w:=fun w=>by
  rw[Fintype.sum_option,p4_v,p4_bs f.pos]
  refine congrArg (· + _) ?_
  simp only[p4_k,p4_L,p4_j,moebiusAct,p4_e,p4_f,p4_b,p4_c,Int.cast_natCast,Int.cast_zero,
   Int.cast_one,mul_one,mul_zero,sub_zero,zero_mul,zero_add,add_zero,one_zpow,div_one]
 have l:g 0 0*g 1 1-g 0 1*g 1 0=1:=b.1
 by
 let m:∀i:Option (Fin q),{k// ∃h,InGamma0 11 h∧p4_k q i*g=h*p4_k q k}
  | none=> if hc:(q:ℤ)∣g 1 0 then ⟨none,by
     rcases hc with⟨c,e⟩
     refine⟨mat2 (g 0 0) (q*g 0 1) c (g 1 1),⟨p4_g (by rw[←l,e];ring1),
       (p4_bw f o).dvd_of_dvd_mul_left (e▸b.2)⟩,?_⟩
     refine p4_H ?_ ?_ ?_ ?_<;>simp only[p4_k,p4_i,p4_e,p4_f,p4_b,p4_c]
     exacts[by ring1,by ring1,by rw[e];ring1,by ring1]⟩
    else let⟨k,hk⟩:=p4_a1 f hc (g 1 1);⟨some k,by
     rcases hk with⟨d,e⟩
     refine⟨mat2 (q*g 0 0) (g 0 1-g 0 0*k.1) (g 1 0) d,⟨p4_g (by rw[←l,e];ring1),b.2⟩,?_⟩
     refine p4_H ?_ ?_ ?_ ?_<;>simp only[p4_k,p4_i,p4_e,p4_f,p4_b,p4_c]
     exacts[by ring1,by ring1,by ring1,by rw[e];ring1]⟩
  | some j=> if ha:(q:ℤ)∣(g 0 0+j.1*g 1 0) then ⟨none,by
     rcases ha with⟨a,e⟩
     refine⟨mat2 a (g 0 1+j.1*g 1 1) (g 1 0) (q*g 1 1),
      ⟨p4_g (by linear_combination l-g 1 1*e),b.2⟩,?_⟩
     refine p4_H ?_ ?_ ?_ ?_<;>simp only[p4_k,p4_i,p4_e,p4_f,p4_b,p4_c]
     exacts[by rw[one_mul,e];ring1,by ring1,by ring1,by ring1]⟩
    else let⟨k,hk⟩:=p4_br f b j ha;⟨some k,hk⟩
 have e:=p4_bq f id Function.injective_id b (fun i=>(m i).1) (fun i=>(m i).2) p
 simpa only[slashTwo,id,←n] using e
open Finset in
private theorem p4_bY {q} (a : Nat.Prime q) (L : q ≠ 11) {u : ℂ} (o : 0 < u.im) :
  u ^ (-2 : ℤ) * p4_v q (-1 / (11 * u)) = -11 * p4_v q u :=
 have f:(q:ℂ)≠0:=Nat.cast_ne_zero.mpr a.ne_zero
 have w:=p4_C o
 have G:=mul_ne_zero p4_F w
 by
 have A:∀j:Fin q,j.1≠0→¬(q:ℤ)∣ -11*j.1:=fun j Q d=>
  (a.dvd_mul.mp (Int.natCast_dvd_natCast.mp (show(q:ℤ)∣((11*j.1:ℕ):ℤ)by
   rw[Nat.cast_mul,Nat.cast_ofNat,←neg_neg ((11:ℤ)*j.1),←neg_mul];exact d.neg_right))).elim
   (fun h=>L ((Nat.prime_dvd_prime_iff_eq a p4_7).mp h))
   (fun h=>j.2.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero Q) h))
 let S:={j:Fin q// j.1≠0}
 let m:Fin q:=⟨0,a.pos⟩
 have y:∀g:Fin q→ℂ,(∑j,g j)=g m+ ∑j:S,g j.1:=fun g=>by
  rw[←add_sum_erase _ _ (mem_univ m)];exact congrArg (_+ ·) (sum_subtype (univ.erase m)
   (fun x=>by simp only[mem_erase,mem_univ,and_true,ne_eq,Fin.ext_iff];rfl) g)
 let b (j:S):=p4_a1 a (A j.1 j.2) 1
 let s (j:S):S:=⟨(b j).1,fun e=>by
  rcases(b j).2 with⟨d,l⟩;rw[e,Nat.cast_zero,mul_zero,zero_add]at l
  have:=a.two_le;exact absurd (Int.le_of_dvd zero_lt_one ⟨d,l⟩) (by omega)⟩
 have P:Function.Injective s:=fun c i e=>Subtype.ext (Fin.ext (by
  rcases(b c).2 with⟨V,R⟩;rcases(b i).2 with⟨U,C⟩
  have O:((b i).1.1:ℤ)=(b c).1.1:=congrArg Nat.cast (congrArg (fun x:S=>x.1.1) e.symm);rw[O]at C
  rcases(Int.isCoprime_iff_gcd_eq_one.mpr (p4_aE a (A _ (s c).2))).symm.dvd_of_dvd_mul_left
   (⟨U-V,by dsimp only[s];linear_combination C-R⟩: (q:ℤ)∣(-11*(s c).1.1)*(c.1.1-i.1.1)) with⟨t,B⟩
  have:=c.1.2;have:=i.1.2;rw[mul_comm]at B
  rcases eq_or_ne t 0 with rfl | H
  · omega
  · refine absurd ((le_mul_of_one_le_right (Nat.cast_nonneg q) (Int.one_le_abs H)).trans_eq
     (by rw[←abs_of_nonneg (Nat.cast_nonneg (α:=ℤ) q),←abs_mul,mul_comm,←B])) (not_le.mpr ?_)
    have:=c.1.2;have:=i.1.2;exact abs_lt.mpr ⟨by omega,by omega⟩))
 have K:(∑j:S,newform11 ((-1/(11*u)+j.1.1)/q))=-11*u^2* ∑k:S,newform11 ((u+k.1.1)/q):=by
  rw[mul_sum,←Fintype.sum_bijective s (Finite.injective_iff_bijective.mp P) _
   (fun k:S=> -11*u^2*newform11 ((u+k.1.1)/q)) fun _=>rfl]
  refine sum_congr rfl fun j _=> ?_
  set k:=(s j).1;rcases(b j).2 with⟨d,l⟩;set h:=mat2 q (-k.1) (-11*j.1.1) d
  have p:InGamma0 11 h:=⟨p4_g (by rw[l];ring1),-j.1.1,by
   change -11*(j.1.1:ℤ)=11*-j.1.1;ring1⟩
  set v:=(u+k.1)/q;have n:=p4_aG a.pos o k.1;have r:=p4_I (p4_l p.1) n
  have T:(1:ℂ)=-11*j.1.1*k.1+q*d:=by exact_mod_cast l
  have E:(h 1 0:ℂ)*v+h 1 1=(1-11*j.1.1*u)/q:=by
   simp only[h,v,p4_b,p4_c];push_cast
   rw[eq_div_iff f,add_mul,mul_assoc,div_mul_cancel₀ _ f];linear_combination -T
  have z:(h 0 0:ℂ)*v+h 0 1=u:=by
   simp only[h,v,p4_e,p4_f,Int.cast_natCast,Int.cast_neg]
   rw[mul_div_cancel₀ _ f,add_neg_cancel_right]
  have D:=p4_E p n;rw[slashTwo]at D;have N:(-1/(11*u)+(j.1.1:ℂ))/q=-1/(11*moebiusAct h v):=by
   have M:(11:ℂ)*moebiusAct h v≠0:=mul_ne_zero p4_F (p4_C (p4_N (p4_l p.1) n))
   rw[eq_div_iff M,div_mul_eq_mul_div,moebiusAct,z,E,
    show(-1/(11*u)+(j.1.1:ℂ))*(11*(u/((1-11*j.1.1*u)/q)))=
     ((-1/(11*u)*(11*u)+11*j.1.1*u))/((1-11*j.1.1*u)/q)by ring1,
    div_mul_cancel₀ _ G,div_div_eq_mul_div,mul_div_assoc,
    show(-1+11*(j.1.1:ℂ)*u)=-(1-11*j.1.1*u)by ring1,neg_mul,
    neg_div,mul_div_cancel₀ _ (show 1-11*(j.1.1:ℂ)*u≠0 from
     fun e=>r (by rw[E,e,zero_div])),div_self f]
  rw[N,p4_P (p4_N (p4_l p.1) n),show newform11 (moebiusAct h v)=((h 1 0:ℂ)*v+h 1 1)^2*newform11 v by
    rw[←D,←mul_assoc,mul_comm (_^2),p4_U r,one_mul],
   ←mul_assoc,mul_assoc (-11:ℂ),←mul_pow,moebiusAct,div_mul_cancel₀ _ r,z]
 have J:p4_v q (-1/(11*u))=-11*u^2*p4_v q u:=by
  have F:0<(u/q).im:=(p4_a5 u q).symm▸div_pos o (Nat.cast_pos.mpr a.pos)
  rw[p4_v,p4_B,←Fin.sum_univ_eq_sum_range,y,K,show(q:ℂ)*(-1/(11*u))=-1/(11*(u/q))by
    rw[eq_comm,←mul_div_assoc (11:ℂ),div_div_eq_mul_div];ring1,
   p4_P F,show(m.1:ℂ)=0 from Nat.cast_zero,add_zero,show -1/(11*u)/q=-1/(11*(q*u))by
    rw[div_div,mul_assoc (11:ℂ),mul_comm u (q:ℂ)],
   p4_P (p4_aM a.pos o),p4_v,p4_B,←Fin.sum_univ_eq_sum_range,y,
   show(m.1:ℂ)=0 from Nat.cast_zero,add_zero,div_pow,mul_pow,
   div_eq_mul_inv (u^2),sq (q:ℂ),mul_inv];linear_combination
   (-11*u^2*((q:ℂ)⁻¹ * newform11 (u/q)+q*newform11 (q*u)))*inv_mul_cancel₀ f
 rw[J];linear_combination -11*p4_v q u*p4_U w
private theorem p4_aq {q} (b : Nat.Prime q) (i : q ≠ 11) (n : ℕ) :
  newform11Coeff (q * n) + (if q ∣ n then (q : ℤ) * newform11Coeff (n / q) else 0) =
   newform11Coeff q * newform11Coeff n :=
 let a:ℂ:=(newform11Coeff q:ℂ)
 let d (z:ℂ):=p4_v q z-a*newform11 z
 let c (m:ℕ):ℂ:=newform11Coeff (q*m)+
  (if q∣m then (q:ℂ)*newform11Coeff (m/q) else 0)-a*newform11Coeff m
 have k:HasFourierExpansion d c:=fun z h=>
  ((p4_bv b.pos z h).sub ((p4_G z h).mul_left a)).congr_fun fun _=>by dsimp only[c];ring1
 by
 have o:∀z,0<z.im→d z=0:=fun z l=>p4_bp
  ((((p4_3.comp (differentiableOn_id.const_mul _) fun _=>p4_aM b.pos).const_mul _).add
   (p4_bt b.pos)).sub (p4_3.const_mul _)) k
  (fun g j w h=>by
   change _*(p4_v q _-_)=p4_v q w-_
   rw[mul_sub,←slashTwo,p4_bX b i j h,←mul_assoc,mul_comm _ a,mul_assoc,← slashTwo,p4_E j h])
  (by simp only[c,mul_zero,dvd_zero,Nat.zero_div,↓reduceIte,p4_af,Int.cast_zero,add_zero,sub_zero])
  (by simp only[c,mul_one,if_neg b.not_dvd_one,p4_ac.1,Int.cast_one,add_zero,sub_self,a])
  (fun u e=>⟨u,le_rfl,by
   change‖u^(-2:ℤ)*d (-1/(11*u))‖≤121*‖d u‖;rw[show u^(-2:ℤ)*d (-1/(11*u))=-11*d u by
    dsimp only[d];rw[mul_sub,p4_bY b i e,p4_P e];linear_combination 11*a*newform11 u*p4_U (p4_C e),
    norm_mul,(by rw[norm_neg,Complex.norm_ofNat]:‖(-11:ℂ)‖=11),(by norm_num1:(121:ℝ)=11+11*10),
     add_mul]
   exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg p4_q.le (by norm_num1)) (norm_nonneg _))⟩) l
 have f:=sub_eq_zero.mp (p4_a0 (fun z h=>(o z h)▸k z h) n)
 dsimp only[c,a]at f;split_ifs at f ⊢ <;> exact_mod_cast f
private theorem p4_Q {u : ℂ} (b : 0 < u.im) (j r : ℕ) (t : ℤ) (c : (j : ℤ) * r - 11 * t = -1) :
  newform11 ((-1 / (11 * u) + j) / 11) = (11 * u) ^ 2 * newform11 ((11 * u + r) / 11) :=
 have a:(11:ℂ)*u≠0:=mul_ne_zero p4_F (p4_C b)
 have e:0<((11*u+(r:ℂ))/11).im:=by
  have:=p4_aG p4_7.pos (p4_S b) r;rwa[Nat.cast_ofNat]at this
 have hs:=p4_E (g:=mat2 j (-t) 11 (-r)) ⟨p4_g (by rw[←neg_eq_iff_eq_neg.mpr c];ring1),1,rfl⟩ e
 have d:(11:ℂ)*((11*u+r)/11)+-(r:ℂ)=11*u:=by ring1
 have f:(j:ℂ)*r-11*t=-1:=by exact_mod_cast c
 have h:moebiusAct (mat2 j (-t) 11 (-r)) ((11*u+r)/11)=(-1/(11*u)+j)/11:=by
  simp only[moebiusAct,p4_e,p4_f,p4_b,p4_c];push_cast;rw[d];rw[div_eq_div_iff a p4_F,
   show(-1/((11:ℂ)*u)+j)*(11*u)=-1/(11*u)*(11*u)+j*(11*u)by ring1,
   div_mul_cancel₀ _ a];linear_combination f
 by
 simp only[slashTwo,p4_b,p4_c,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast,d,h]at hs
 rw[←hs,←mul_assoc,mul_comm (_^2),p4_U a,one_mul]
open Finset in
private theorem p4_aH (n : ℕ) : newform11Coeff (11 * n) = newform11Coeff n :=
 have b:=p4_7
 have q:∀g,InGamma0 11 g→∀z,0<z.im→slashTwo (p4_B 11) g z=p4_B 11 z:=fun g c z f=>by
   let l (j:Fin 11):=p4_br b c j fun s=>absurd (Int.le_of_dvd zero_lt_one (show(11:ℤ)∣1 by
     have r:g 0 0*g 1 1-g 0 1*g 1 0=1:=c.1;rw[←r]
     have o:=dvd_sub s (dvd_mul_of_dvd_right c.2 (j.1:ℤ));rw[add_sub_cancel_right]at o
     exact dvd_sub (dvd_mul_of_dvd_left o _) (dvd_mul_of_dvd_right c.2 _))) (by omega)
   have e:=p4_bq b some (Option.some_injective _) c (fun j=>(l j).1) (fun j=>(l j).2) f
   simpa only[slashTwo,←p4_bs b.pos] using e
 let d (z:ℂ):=p4_B 11 z-newform11 z
 let i (m:ℕ):ℂ:=newform11Coeff (11*m)-newform11Coeff m
 have p:HasFourierExpansion d i:=fun z h=>
  ((p4_bu b.pos z h).sub (p4_G z h)).congr_fun fun _=>sub_mul _ _ _
 by
 have t:∀z,0<z.im→d z=0:=fun z f=>p4_bp ((p4_bt b.pos).sub p4_3) p (fun g c w h=>by
   change _*(p4_B 11 _-_)=p4_B 11 w-_;rw[mul_sub,←slashTwo,←slashTwo,q g c w h,p4_E c h])
  (by simp only[i,sub_self])
  (by simp only[i,mul_one,p4_ac.2.2.2.2.2.2.2,p4_ac.1,sub_self])
  (fun u a=>⟨11*u,by rw[p4_as];exact le_mul_of_one_le_left a.le (by norm_num1),by
   have hs:(∑j∈range 11,newform11 ((-1/(11*u)+j)/11))=-11*(11*u)^2*newform11 (11*u)+
     (11*u)^2*((∑k∈range 11,newform11 ((11*u+k)/11))-newform11 u):=by
    simp only[sum_range_succ,range_zero,sum_empty,zero_add]
    rw[p4_Q a 1 10 1 rfl,p4_Q a 2 5 1 rfl,p4_Q a 3 7 2 rfl,p4_Q a 4 8 3 rfl,p4_Q a 5 2 1 rfl,
     p4_Q a 6 9 5 rfl,p4_Q a 7 3 2 rfl,p4_Q a 8 4 3 rfl,p4_Q a 9 6 5 rfl,p4_Q a 10 1 1 rfl]
    simp only[Nat.cast_zero,add_zero,show -1/(11*u)/11=-1/(11*(11*u))by ring1,p4_P (p4_S a),
     mul_div_cancel_left₀ u p4_F,Nat.cast_one,Nat.cast_ofNat];ring1
   change‖u^(-2:ℤ)*d (-1/(11*u))‖≤121*‖d (11*u)‖;rw[show u^(-2:ℤ)*d (-1/(11*u))=121*d (11*u)by
    dsimp only[d,p4_B];rw[Nat.cast_ofNat,hs,p4_P a];linear_combination p4_U (p4_C a)*
     (11* ∑k∈range 11,newform11 ((11*u+k)/11)-121*newform11 (11*u)),
    norm_mul,Complex.norm_ofNat]⟩) f
 exact Int.cast_inj.mp (sub_eq_zero.mp (p4_a0 (fun z h=>(t z h)▸p z h) n))
private theorem p4_bZ : IsNormalizedHeckeEigenform 11 (trivialCharMod 11) newform11
  (fun n => (newform11Coeff n : ℂ)) :=
 have i:=p4_ac.1
 have b:=p4_ac.2.2.2.2.2.2.2
 by
 have u:∀q k:ℕ,Nat.Prime q→(newform11Coeff (q^(k+2)):ℂ)=
   newform11Coeff q*newform11Coeff (q^(k+1)) -
    trivialCharMod 11 q*q*newform11Coeff (q^k):=fun q k a=>by
  rcases eq_or_ne q 11 with rfl | ne
  · simp only[trivialCharMod,Nat.cast_ofNat,show Int.gcd 11 11=11 from rfl,(by norm_num1:(11:ℕ)≠1),
     ↓reduceIte,zero_mul,sub_zero,pow_succ' 11,p4_aH,b,Int.cast_one,one_mul]
  · have o:=p4_aq a ne (q^(k+1));rw[←pow_succ',if_pos (dvd_pow_self q k.succ_ne_zero),
     show q^(k+1)/q=q^k by rw[pow_succ',Nat.mul_div_cancel_left _ a.pos]]at o
    rw[trivialCharMod,Nat.cast_ofNat,if_pos (Int.isCoprime_iff_gcd_eq_one.mp (p4_bw a ne).symm),
     one_mul]
    exact eq_sub_of_add_eq (by exact_mod_cast o)
 have j:∀q e r:ℕ,Nat.Prime q→¬q∣r→
   newform11Coeff (q^e*r)=newform11Coeff (q^e)*newform11Coeff r:=fun q e r a c=>by
  induction e using Nat.strong_induction_on with | h e ih=>match e with
   | 0=>rw[pow_zero,one_mul,i,one_mul]
   | 1=>
     rw[pow_one];rcases eq_or_ne q 11 with rfl | ne
     · rw[p4_aH,b,one_mul]
     · have h:=p4_aq a ne r;rwa[if_neg c,add_zero]at h
   | d+2=>
     rcases eq_or_ne q 11 with rfl | ne
     · rw[pow_succ',mul_assoc,p4_aH,ih (d+1) (by omega),p4_aH]
     · have s:=p4_aq a ne (q^(d+1)*r);have p:=p4_aq a ne (q^(d+1))
       rw[if_pos (dvd_mul_of_dvd_left (dvd_pow_self q d.succ_ne_zero) r),←mul_assoc,←pow_succ',
        show q^(d+1)*r/q=q^d*r by
         rw[pow_succ',mul_assoc,Nat.mul_div_cancel_left _ a.pos],
        ih (d+1) (by omega),ih d (by omega)]at s
       rw[if_pos (dvd_pow_self q d.succ_ne_zero),←pow_succ',
        show q^(d+1)/q=q^d by rw[pow_succ',Nat.mul_div_cancel_left _ a.pos]]at p
       linear_combination s-newform11Coeff r*p
 have v:∀m n:ℕ,m.Coprime n→(newform11Coeff (m*n):ℂ)=newform11Coeff m*newform11Coeff n:=fun m=>by
  induction m using Nat.strong_induction_on with | h m ih=>
   intro n l;rcases eq_or_ne m 0 with rfl | g
   · rw[zero_mul,p4_af,Int.cast_zero,zero_mul]
   rcases eq_or_ne m 1 with rfl | w
   · rw[one_mul,i,Int.cast_one,one_mul]
   set q:=m.minFac;have a:=Nat.minFac_prime w;set e:=m.factorization q;set r:=m/q^e
   have f:q^e*r=m:=Nat.mul_div_cancel' (Nat.ordProj_dvd m q);have c:=Nat.not_dvd_ordCompl a g
   have t:r<m:=f▸lt_mul_of_one_lt_left (Nat.pos_of_ne_zero fun h=>g (by rw[←f,h,mul_zero]))
    (one_lt_pow₀ a.one_lt (a.factorization_pos_of_dvd g m.minFac_dvd).ne')
   rw[←f,mul_assoc,j q e _ a fun h=>(a.dvd_mul.mp h).elim c fun d=>
    a.not_dvd_one (l.gcd_eq_one▸Nat.dvd_gcd m.minFac_dvd d),j q e r a c,Int.cast_mul,Int.cast_mul,
   ih r t n (l.coprime_dvd_left ⟨q^e,f.symm.trans (mul_comm _ _)⟩),mul_assoc]
 exact⟨p4_aZ,p4_G,by dsimp only;rw[p4_af,Int.cast_zero],by dsimp only;rw[i,Int.cast_one],v,u⟩
open Complex Real in
private theorem p4_nwf :
  IsWeightTwoNewform 11 (trivialCharMod 11) newform11 (fun n => (newform11Coeff n : ℂ)) :=
 ⟨p4_bZ,fun M Md Ml ch g b hg _=>
 let ⟨⟨t,R,P,_⟩,gf,b0,b1,_,_⟩:=(p4_7.eq_one_or_self_of_dvd M Md).resolve_right Ml.ne▸hg
 have m:∀x:ℤ,ch (x+1)=ch x:=fun x=>by have:=t.2.2.2.1 x;rwa[Nat.cast_one]at this
 have U:∀a:ℤ,ch a=1:=fun a=>Int.induction_on a
  ((m 0).symm.trans ((zero_add (1:ℤ)).symm▸t.2.1)) (fun i h=>(m i).trans h)
  fun i h=>(m (-(i:ℤ)-1)).symm.trans (by rwa[sub_add_cancel])
 have H:∀n,∀A,IsSL2Z A→(A 1 0).natAbs=n→∃e,p4_u A e:=fun n=>
  Nat.strongRecOn (motive:=fun n=>∀A,IsSL2Z A→(A 1 0).natAbs=n→∃e,p4_u A e) n fun n ih A hA hn=>by
   rcases eq_or_ne (A 1 0) 0 with f | f
   · rcases p4_aV hA f with e | e;exacts[⟨_,e▸p4_O _⟩,⟨_,e▸p4_t p4_2 (p4_O _)⟩]
   · set q:=A 1 1/A 1 0;have N:IsSL2Z (mat2 1 (-q) 0 1):=by change 1*1 - -q*0=1;ring1
     set B:=A*mat2 1 (-q) 0 1*mat2 0 (-1) 1 0;have W:B 1 0=A 1 1 % A 1 0:=by
      simp only[B,p4_i,p4_e,p4_f,p4_b,p4_c];rw[Int.emod_def];ring1
     have lt:(B 1 0).natAbs<n:=by
      rw[←hn,W,←Int.ofNat_lt,Int.natCast_natAbs,abs_of_nonneg (Int.emod_nonneg _ f)]
      exact Int.emod_lt _ f
     rcases ih _ lt B (p4_s (p4_s hA N) (p4_g rfl)) rfl with⟨_,O⟩
     exact⟨_,p4_D (p4_t (p4_t (p4_t O p4_2) p4_W) (p4_O q)) (by
      simp only[B,mul_assoc]
      refine p4_H ?_ ?_ ?_ ?_<;>simp only[p4_i,p4_e,p4_f,p4_b,p4_c]<;>ring1) rfl⟩
 let Q (z:ℂ):=g z^6/dedekindEta z^24
 have E:∀A,IsSL2Z A→∀w,0<w.im→Q (moebiusAct A w)=Q w:=fun A hA=>
  let ⟨k,_,L⟩:=H _ A hA rfl
  fun w l=>
  have s:=P A ⟨hA,one_dvd _⟩ w l
  by
  rw[U,one_mul,slashTwo]at s;have D:=p4_I (p4_l hA) l
  have S:g (moebiusAct A w)=((A 1 0:ℂ)*w+A 1 1)^2*g w:=by
   rw[←s,←mul_assoc,mul_comm (_^2),p4_U D,one_mul]
  have T:dedekindEta (moebiusAct A w)^24=((A 1 0:ℂ)*w+A 1 1)^12*dedekindEta w^24:=by
   rw[show(24:ℕ)=2*12 from rfl,pow_mul,pow_mul,L w l,mul_pow,mul_pow,←Complex.exp_nat_mul,
    show(12:ℕ)*((k:ℂ)*π*I/6)=(k:ℤ)*(2*π*I)by
     push_cast;ring1,Complex.exp_int_mul,exp_two_pi_mul_I,one_zpow,one_mul]
  simp only[Q,S,T,mul_pow,←pow_mul,mul_div_mul_left _ _ (pow_ne_zero 12 D)]
 let ⟨C,hC,Cb⟩:=p4_ah 1 (by norm_num1:(0:ℝ)<1/22) gf fun j h=>(show j=0 by omega)▸b0
 let ⟨c,p,_,y⟩:=p4_bn
 let K:=(C/c)^6
 have o:=pow_pos (div_pos hC p) 6
 have F:∀w,1/22≤w.im→‖Q w‖≤K*p4_a w.im:=fun w d=>by
  have G:=(by norm_num1:(0:ℝ)≤1/22).trans d
  have V:‖g w‖≤C*p4_a w.im:=by have:=Cb w d;rwa[Nat.cast_one,one_mul]at this
  rw[norm_div,norm_pow,norm_pow,div_le_iff₀ ((mul_pos (pow_pos p 6) (exp_pos _)).trans_le (y w d))]
  refine(pow_le_pow_left₀ (norm_nonneg _) V 6).trans ((show(C*p4_a w.im)^6≤
    K*p4_a w.im*(c^6*p4_a w.im)by
   have J:K*c^6=C^6:=by dsimp only[K];rw[div_pow,div_mul_cancel₀ _ (pow_ne_zero 6 p.ne')]
   rw[mul_pow,show K*p4_a w.im*(c^6*p4_a w.im)=C^6*(p4_a w.im*p4_a w.im)by
     rw[←J];ring1,p4_a,←Real.exp_nat_mul,←Real.exp_add]
   refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hC.le 6)
   rw[Nat.cast_ofNat,show(6:ℝ)*(-2*π*w.im)=-2*π*w.im+-2*π*w.im - 8*(π*w.im)by ring1]
   exact sub_le_self _ (mul_nonneg (by norm_num1) (mul_nonneg pi_pos.le G))).trans
   (mul_le_mul_of_nonneg_left (y w d) (mul_nonneg o.le (exp_nonneg _))))
 have X:∀z,0<z.im→Q z=0:=fun z=>p4_bo
  ((R.pow 6).div (p4_aR.pow 24) fun _ h=>pow_ne_zero 24 (p4_az h))
  (fun A hA=>E A hA.1) o F fun u d=>by
   have r:0<u.im:=(by norm_num1:(0:ℝ)<1/22).trans_le d;change‖Q (-1/(11*u))‖≤_
   rw[show -1/(11*u)=moebiusAct (mat2 0 (-1) 1 0) (11*u) from(p4_aU _).symm,
    E (mat2 0 (-1) 1 0) (p4_g rfl) (11*u) (p4_S r)]
   have v:u.im≤((11:ℂ)*u).im:=by rw[p4_as];exact le_mul_of_one_le_left r.le (by norm_num1)
   exact(F _ (d.trans v)).trans (mul_le_mul_of_nonneg_left (p4_av v) o.le)
 one_ne_zero (b1.symm.trans (p4_a0 (fun z h=>
  (eq_zero_of_pow_eq_zero ((div_eq_zero_iff.mp (X z h)).resolve_right
   (pow_ne_zero 24 (p4_az h))))▸gf z h) 1))⟩
open MeasureTheory Set in
private theorem p4_bx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}
  (e : a ≤ b) (d : IntegrableOn f (Ioc a b)) (c : IntegrableOn f (Ioi b)) :
  IntegrableOn f (Ioi a) ∧ (∫ y in Ioc a b, f y) + (∫ y in Ioi b, f y) = ∫ y in Ioi a, f y := by
 rw[←Ioc_union_Ioi_eq_Ioi e]
 exact⟨d.union c,(setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi d c).symm⟩
open Complex Real MeasureTheory Set in
private theorem p4_ai : IntegrableOn (fun y : ℝ => newform11 (y * I)) (Ioi 0) :=
 let ⟨C,hC,Cb⟩:=p4_aY (by norm_num1:(0:ℝ)<1/11)
 have e:ContinuousOn (fun y:ℝ=>newform11 (y*I)) (Ioi 0):=
  p4_3.continuousOn.comp (continuous_ofReal.continuousOn.mul continuousOn_const) fun _ h=>p4_8 h
 by
 refine(p4_bx zero_le_one
  ((integrableOn_const (C:=11*C) (hs:=measure_Ioc_lt_top.ne) (hC:=ENNReal.coe_ne_top)).mono'
   ((e.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
   ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y c=> ?_)))
  (((integrableOn_exp_mul_Ioi p4_aj 1).const_mul C).mono'
   ((e.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
   ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y c=>by
    have b:=Cb (y*I) ((p4_x y).symm▸((by norm_num1:(1/11:ℝ)≤1).trans (mem_Ioi.mp c).le))
    rwa[p4_x]at b)))).1
 set u:=(11*y)⁻¹
 have d:=mul_pos p4_q c.1
 have a:=inv_pos.mpr d
 have i:1/11≤u:=by
  rw[one_div];exact inv_anti₀ d ((mul_le_mul_of_nonneg_left c.2 p4_q.le).trans_eq (mul_one _))
 have f:(y:ℂ)*I=-1/(11*((u:ℂ)*I)):=by
  rw[eq_div_iff (mul_ne_zero p4_F (mul_ne_zero (ofReal_ne_zero.mpr a.ne') I_ne_zero))]
  have r:(11:ℝ)*u*y=1:=by rw[mul_right_comm];exact mul_inv_cancel₀ d.ne'
  linear_combination ((11:ℂ)*u*y)*I_sq-(by exact_mod_cast r:(11:ℂ)*u*y=1)
 rw[f,p4_P (p4_8
  a),norm_mul,norm_mul,(by rw[norm_neg,Complex.norm_ofNat]:‖(-11:ℂ)‖=11),norm_pow,norm_mul,norm_I,
   mul_one,
  norm_real,Real.norm_of_nonneg a.le]
 have g:u^2≤rexp (2*π*u):=by
  have j:u≤rexp (π*u):=((le_mul_of_one_le_left a.le (one_le_two.trans two_le_pi)).trans
    (le_add_of_nonneg_right zero_le_one)).trans (add_one_le_exp (π*u))
  rw[show 2*π*u=(2:ℕ)*(π*u)by rw[Nat.cast_ofNat];ring1,Real.exp_nat_mul]
  exact pow_le_pow_left₀ a.le j 2
 refine((mul_le_mul_of_nonneg_left (Cb (u*I) ((p4_x u).symm▸i))
  (mul_nonneg p4_q.le (sq_nonneg u))).trans
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g p4_q.le)
   (mul_nonneg hC.le (exp_nonneg _)))).trans_eq ?_
 rw[p4_x,p4_a,show 11*rexp (2*π*u)*(C*rexp (-2*π*u))=
   11*C*(rexp (2*π*u)*rexp (-2*π*u))by ring1,←Real.exp_add,
  show 2*π*u+-2*π*u=0 by ring1,Real.exp_zero,mul_one]
open Complex MeasureTheory Set in
private theorem p4_4 (r : ℚ) : IntegrableOn (fun y : ℝ => newform11 (r + y * I)) (Ioi 0) :=
 (p4_ai.sub (((oldformCuspPeriod_integrable_and_horizontal_limit p4_aZ 1 zero_lt_one 0 r).1
  ).const_mul (-I))).congr_fun (fun y _=>by
  dsimp only[Pi.sub_apply];simp
   only[zpow_zero,one_mul,ofReal_one,←mul_assoc,neg_mul,I_mul_I,neg_neg,
   sub_sub_cancel]) measurableSet_Ioi
open Complex Real Filter Finset in
private theorem p4_aI {y : ℝ} (d : 0 < y) :
  (newform11 (y * I)).im = 0 ∧ 0 < (newform11 (y * I)).re :=
 have g:∀{a:ℝ},0<a→∃P:ℝ,0<P∧(∏' n:ℕ,(1-p4_m (a*I)^(n+1)))=P:=fun{a} ha=>
   have h:=p4_aO ha
   have c:‖(p4_a a:ℂ)‖<1:=by rwa[norm_real,p4_a,norm_of_nonneg (exp_nonneg _)]
   have i:p4_m (a*I)=p4_a a:=by
    rw[p4_m,p4_a,ofReal_exp];exact congrArg cexp (by push_cast;linear_combination 2*(π:ℂ)*a*I_sq)
   let Z:=∏' n:ℕ,(1-(p4_a a:ℂ)^(n+1))
   have f:Tendsto (fun N=>((∏n∈range N,(1-p4_a a^(n+1)):ℝ):ℂ)) atTop (nhds Z):=
    (p4_aa c).1.hasProd.tendsto_prod_nat.congr fun _=>by push_cast;rfl
   have b:Z=Z.re:=Complex.ext rfl ((tendsto_nhds_unique ((continuous_im.tendsto Z).comp f)
    (tendsto_const_nhds.congr fun _=>(ofReal_im _).symm)).trans (ofReal_im _).symm)
   ⟨Z.re,lt_of_le_of_ne (ge_of_tendsto ((continuous_re.tendsto Z).comp f)
    (Eventually.of_forall fun _=>show 0≤∏n∈range _,(1-p4_a a^(n+1)) from prod_nonneg fun _
     _=>sub_nonneg.mpr (pow_le_one₀ (exp_nonneg _) h.le)))
    fun e=>(p4_aa c).2 (b.trans (e▸ofReal_zero)),i▸b⟩
 let ⟨P,k,m⟩:=g d
 let ⟨Q,j,l⟩:=g (mul_pos p4_q d)
 by
 rw[show newform11 (y*I)=((p4_a y*P^2*Q^2:ℝ):ℂ)by
  rw[newform11,dedekindEta,dedekindEta,p4_J,p4_J,show(11:ℂ)*(y*I)=((11*y:ℝ):ℂ)*I by
   push_cast;ring1,m,l,mul_pow,mul_pow,mul_mul_mul_comm,←Complex.exp_nat_mul,←Complex.exp_nat_mul,
   ←Complex.exp_add,show(2:ℕ)*(π*I*(y*I)/12)+(2:ℕ)*(π*I*(((11*y:ℝ):ℂ)*I)/12)=((-2*π*y:ℝ):ℂ)by
    simp only[Nat.cast_ofNat,ofReal_mul,ofReal_neg,ofReal_ofNat]
    linear_combination 2*(π:ℂ)*y*I_sq,←ofReal_exp,←p4_a,ofReal_mul,ofReal_mul,ofReal_pow,
    ofReal_pow,mul_assoc],
  ofReal_im,ofReal_re]
 exact⟨rfl,mul_pos (mul_pos (exp_pos _) (sq_pos_of_pos k)) (sq_pos_of_pos j)⟩
open Complex Real MeasureTheory Set in
private theorem p4_opp : 0 < omega11Plus := mul_pos (mul_pos (by norm_num1:(0:ℝ)<10) pi_pos)
  ((setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
   (Filter.Eventually.of_forall fun _ h=>(p4_aI h).2.le))
   (reCLM.integrable_comp p4_ai)).mpr (by
   rw[inter_eq_right.mpr fun _ hy=>Function.mem_support.mpr (p4_aI (mem_Ioi.mp hy)).2.ne',
    volume_Ioi]
   exact ENNReal.zero_lt_top))
open Complex in
private theorem p4_b0 {u : ℝ} (e : 0 < u) :
  newform11 (1 / 3 + ((99 * u)⁻¹ : ℝ) * I) = 99 * (u : ℂ) ^ 2 * newform11 (1 / 3 + u * I) :=
 have d:=ofReal_ne_zero.mpr e.ne'
 let z:ℂ:=1/3+u*I
 have c:0<z.im:=by rw[add_im,show(1/3:ℂ).im=0
  by rw[one_div,inv_im,im_ofNat,neg_zero,zero_div],zero_add,p4_x];exact e
 have a:=p4_C c
 let w:=-1/(11*z)
 have b:w*(11*z)=-1:=div_mul_cancel₀ _ (mul_ne_zero p4_F a)
 have h:(11:ℂ)*w+3=3*u*I/z:=(eq_div_iff a).mpr (by dsimp only[z]at b ⊢;linear_combination b)
 have i:3*(u:ℂ)*I/z≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num1) d) I_ne_zero) a
 have k:moebiusAct (mat2 4 1 11 3) w=1/3+((99*u)⁻¹ : ℝ)*I:=by
  simp only[moebiusAct,p4_e,p4_f,p4_b,p4_c];push_cast;rw[h,div_eq_iff i]
  refine mul_right_cancel₀ a ?_
  have j:=inv_mul_cancel₀ d;have f:=div_mul_cancel₀ (3*(u:ℂ)*I) a;dsimp only[z]at b f ⊢
  linear_combination (4/11:ℂ)*b-(1/3+99⁻¹ * (u:ℂ)⁻¹ * I)*f-33⁻¹ * I^2*j-33⁻¹ * I_sq
 have hs:=p4_E (g:=mat2 4 1 11 3) ⟨p4_g rfl,1,rfl⟩ (p4_aN (p4_S c))
 by
 rw[slashTwo,p4_b,p4_c,Int.cast_ofNat,Int.cast_ofNat,h,k,p4_P c]at hs
 rw[show newform11 (1/3+((99*u)⁻¹ : ℝ)*I)=(3*(u:ℂ)*I/z)^2*(-11*z^2*newform11 z)by
  rw[←hs,←mul_assoc,mul_comm (_^2),p4_U i,one_mul],div_pow,show(3*(u:ℂ)*I)^2=-9*u^2
   by rw[mul_pow,I_sq];ring1,
  div_eq_mul_inv,show -9*(u:ℂ)^2*(z^2)⁻¹ * (-11*z^2*newform11 z)=
   (z^2)⁻¹ * z^2*(99*u^2*newform11 z)by ring1,
  inv_mul_cancel₀ (pow_ne_zero 2 a),one_mul]
open Complex Real in
private noncomputable def p4_R (n : ℕ) : ℂ := if n=0 then 0 else newform11Coeff n/(2*π*I*n)
open Complex Real in
private noncomputable def p4_A (z : ℂ) : ℂ := ∑' n:ℕ,p4_R n*cexp (2*π*I*n*z)
open Complex Real in
private theorem p4_aJ : HasFourierExpansion p4_A p4_R := fun z hz=>
 (Summable.of_norm_bounded (p4_G z hz).summable.norm fun n=>by
  dsimp only[p4_R];split_ifs with h
  · rw[zero_mul,norm_zero];exact norm_nonneg _
  rw[norm_mul,norm_mul,norm_div]
  refine mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) ?_) (norm_nonneg _)
  rw[norm_mul,norm_mul,norm_I,mul_one,norm_mul,Complex.norm_ofNat,norm_real,Complex.norm_natCast,
   Real.norm_of_nonneg pi_pos.le]
  exact one_le_mul_of_one_le_of_one_le
   (one_le_mul_of_one_le_of_one_le one_le_two (one_le_two.trans two_le_pi))
   (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h))).hasSum
open Complex Real in
private theorem p4_aK {z : ℂ} (b : 0 < z.im) : HasDerivAt p4_A (newform11 z) z :=
 let a:=z.im/2
 have f:=half_pos b
 have c:a<z.im:=half_lt_self b
 have d:=p4_bj p4_G 0 f
 by
 simp only[add_zero]at d;have e:=hasDerivAt_tsum_of_isPreconnected
  (u:=fun n=>‖(newform11Coeff n:ℂ)‖*p4_a (n*a))
  (g:=fun n w=>p4_R n*cexp (2*π*I*n*w))
  (g':=fun n w=>newform11Coeff n*cexp (2*π*I*n*w))
  d (isOpen_lt continuous_const continuous_im) (convex_halfSpace_im_gt a).isPreconnected
  (fun n w _=>by
   rcases eq_or_ne n 0 with rfl | ne
   · simp only[p4_R,↓reduceIte,p4_af,Int.cast_zero,zero_mul];exact hasDerivAt_const w 0
   · have h:=mul_ne_zero p4_a4 (Nat.cast_ne_zero.mpr ne)
     rw[p4_R,if_neg ne];exact(((hasDerivAt_id w).const_mul (2*π*I*n)).cexp.const_mul
      ((newform11Coeff n:ℂ)/(2*π*I*n))).congr_deriv
      (by rw[mul_one,←mul_assoc,mul_right_comm _ _ (2*(π:ℂ)*I*n),div_mul_cancel₀ _ h];rfl))
  (fun n w (hw:a<w.im)=>by
   rw[norm_mul,p4_9,norm_pow,p4_Y];simp only[p4_a,←Real.exp_nat_mul]
   refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)
   rw[show(n:ℝ)*(-2*π*w.im)=-2*π*(n*w.im)by ring1]
   exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg n)) p4_aj.le)
  c (p4_aJ z b).summable c
 rwa[(p4_G z b).tsum_eq]at e
open Complex Real MeasureTheory Set Filter in
private theorem p4_by (x : ℝ) {a : ℝ} (d : 0 < a)
  (e : IntegrableOn (fun y : ℝ => newform11 (x + y * I)) (Ioi a)) :
  -p4_A (x + a * I) = ∫ y in Ioi a, I * newform11 (x + y * I) :=
 let ⟨C,_,Cb⟩:=p4_ah 1 d p4_aJ fun j h=>by
  rw[show j=0 by omega,p4_R,if_pos rfl]
 have f:∀y∈Ici a,HasDerivAt (fun y:ℝ=>p4_A (x+y*I)) (I*newform11 (x+y*I)) y:=fun y (c:a≤y)=>by
  have g:=(((ofRealCLM.hasDerivAt (x:=y)).mul_const I).const_add (x:ℂ)).congr_deriv (one_mul I)
  exact((p4_aK ((p4_at x y).symm▸d.trans_le c)).comp y g).congr_deriv (mul_comm _ I)
 by
 simpa only[zero_sub] using(integral_Ioi_of_hasDerivAt_of_tendsto' f (e.const_mul I)
  (squeeze_zero_norm' (a:=fun y:ℝ=>C*rexp (-2*π*y)) (by
   filter_upwards [eventually_ge_atTop a] with y c
   have b:=Cb (x+y*I) ((p4_at x y).symm▸c);rwa[Nat.cast_one,one_mul,p4_at]at b) (p4_aw C))).symm
open Real in
private theorem p4_5 (n : ℕ) : Real.sin (2 * π * n / 3) =
  if n%3 = 0 then 0 else if n%3 = 1 then √3 / 2 else -(√3 / 2) :=
 have a:Real.sin (2*π/3)=√3/2:=by
  rw[show 2*π/3=π-π/3 by ring1,sin_pi_sub,sin_pi_div_three]
 have ne:(n:ℝ)=3*(n/3:ℕ)+(n%3:ℕ):=by
  exact_mod_cast (Nat.div_add_mod n 3).symm
 by
 rw[ne,show 2*π*(3*(n/3:ℕ)+(n%3:ℕ))/3=
  2*π*(n%3:ℕ)/3+((n/3:ℕ):ℤ)*(2*π)by rw[Int.cast_natCast];ring1,sin_add_int_mul_two_pi]
 rcases(show n%3=0∨n%3=1∨n%3=2 by omega) with h | h | h
 · rw[h,if_pos rfl,Nat.cast_zero,mul_zero,zero_div,sin_zero]
 · rw[h,if_neg one_ne_zero,if_pos rfl,Nat.cast_one,mul_one,a]
 · rw[h,if_neg (by omega),if_neg (by omega),Nat.cast_ofNat,
    show 2*π*2/3=-(2*π/3)+((1:ℤ):ℝ)*(2*π)by rw[Int.cast_one];ring1,
    sin_add_int_mul_two_pi,Real.sin_neg,a]
open Real in
private noncomputable def p4_w (q : ℝ) (m : ℕ) : ℝ :=
 newform11Coeff (m+1)*Real.sin (2*π*(m+1:ℕ)/3)/(2*π*(m+1:ℕ))* q^(m+1)
open Complex Real MeasureTheory Set Finset in
private theorem p4_bz {a : ℝ} (p : 1 / 10 ≤ a) (X : a ≤ 10 / 99) :
  0 < ∫ y in Ioi a, (newform11 (1 / 3 + y * I)).im := by
 have g:=(by norm_num1:(0:ℝ)<1/10).trans_le p;rcases(show 2/5≤p4_a a∧p4_a a≤14/25 by
   have g:=(by norm_num1:(0:ℝ)<1/10).trans_le p
   have F:∀(n:ℕ) (x:ℝ),0≤1+x→(1+x)^n≤rexp (n*x):=fun n x V=>by
    rw[Real.exp_nat_mul];exact pow_le_pow_left₀ V ((add_comm (1:ℝ) x).trans_le (add_one_le_exp x)) n
   have S:(3:ℝ)≤π:=by have h:=sin_lt (div_pos pi_pos (by norm_num1:(0:ℝ)<6));rw[sin_pi_div_six]at h;
                      linarith
   have c:p4_a a≤14/25:=by
    have u :-2*π*a≤-(3/5):=by
     have m:=mul_le_mul S p (by norm_num1) pi_pos.le;rw[show -2*π*a=-(3/5)-2*(π*a-3*(1/10))by ring1]
     exact sub_le_self _ (mul_nonneg two_pos.le (sub_nonneg.mpr m))
    have i:=F 10 (3/50) (by norm_num1);rw[Nat.cast_ofNat,show(10:ℝ)*(3/50)=3/5 by norm_num1]at i
    exact((exp_le_exp.mpr u).trans_eq (Real.exp_neg _)).trans
     ((inv_le_comm₀ (exp_pos _) (by norm_num1)).mpr
      ((by norm_num1:(14/25:ℝ)⁻¹ ≤ (1+3/50)^10).trans i))
   have d:2/5≤p4_a a:=by
    have i:=F 4 (-(20/99)) (by norm_num1)
    rw[Nat.cast_ofNat,show(4:ℝ)*-(20/99)=-(80/99)by norm_num1]at i
    have U:(2/5:ℝ)≤(1+-(20/99))^4:=by norm_num1
    have u :-(80/99)≤-2*π*a:=by
     have m:=mul_le_mul pi_le_four X g.le (by norm_num1)
     rw[show -(80/99:ℝ)=-2*π*a-2*(4*(10/99)-π*a)by ring1]
     exact sub_le_self _ (mul_nonneg two_pos.le (sub_nonneg.mpr m))
    exact(U.trans i).trans (exp_le_exp.mpr u)
   exact⟨d,c⟩) with⟨d,c⟩
 set q:=p4_a a;have b:0<q:=exp_pos _;have D:IntegrableOn (fun y:ℝ=>newform11 (1/3+y*I)) (Ioi a):=
  ((by norm_num1:((1/3:ℚ):ℂ)=1/3)▸p4_4 (1/3)).mono_set (Ioi_subset_Ioi g.le)
 have t:((1/3:ℝ):ℂ)=1/3:=by push_cast;rfl
 have T:(∫y in Ioi a,(newform11 (1/3+y*I)).im)=(p4_A (1/3+a*I)).re:=
  have A:=congrArg re (p4_by (1/3) g (t.symm▸D))
  have P:(∫y in Ioi a,I*newform11 (1/3+y*I)).re=
    ∫y in Ioi a,(I*newform11 (1/3+y*I)).re:=
   (reCLM.integral_comp_comm (D.const_mul I)).symm
  by
  rw[t,neg_re,P,setIntegral_congr_fun measurableSet_Ioi fun(y:ℝ) _=>
   show(I*newform11 (1/3+y*I)).re=-(newform11 (1/3+y*I)).im by
    rw[mul_re,I_re,I_im,zero_mul,one_mul,zero_sub],integral_neg]at A
  exact neg_inj.mp A.symm
 have H:0<((1/3:ℂ)+a*I).im:=by rw[←t,p4_at];exact g
 have B:=by have B:=(hasSum_nat_add_iff' 1).mpr (p4_aJ (1/3+a*I) H);simp only[
  Finset.range_one,sum_singleton,p4_R,↓reduceIte,zero_mul,sub_zero]at B;exact B
 have L:=(hasSum_nat_add_iff' 7).mpr ((reCLM.hasSum B).congr_fun fun m=>show p4_w q m=_ by
   symm;dsimp only[Function.comp_apply,p4_R,p4_w];rw[if_neg m.succ_ne_zero]
   change((newform11Coeff (m+1):ℂ)/(2*π*I*(m+1:ℕ))*_).re=_;rw[
    show(newform11Coeff (m+1):ℂ)/(2*π*I*(m+1:ℕ))=-((newform11Coeff (m+1)/(2*π*(m+1:ℕ)):ℝ):ℂ)*I by
     simp only[ofReal_div,ofReal_intCast,ofReal_mul,ofReal_ofNat,ofReal_natCast]
     rw[div_eq_mul_inv,div_eq_mul_inv,mul_inv (2*(π:ℂ)*I),mul_inv (2*(π:ℂ)),inv_I];ring1,
    show 2*(π:ℂ)*I*(m+1:ℕ)*(1/3+a*I)=((-2*π*(m+1:ℕ)*a:ℝ):ℂ)+((2*π*(m+1:ℕ)/3:ℝ):ℂ)*I by
     simp only[ofReal_mul,ofReal_div,ofReal_neg,ofReal_ofNat,ofReal_natCast]
     linear_combination 2*(π:ℂ)*(m+1:ℕ)*a*I_sq,
    Complex.exp_add,←ofReal_exp,show rexp (-2*π*(m+1:ℕ)*a)=q^(m+1)by
     simp only[q,p4_a,←Real.exp_nat_mul];exact congrArg rexp (by ring1),
    exp_mul_I,←ofReal_cos,←ofReal_sin]
   simp only[neg_mul,mul_re,mul_im,add_re,add_im,neg_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,
    mul_one,zero_mul,add_zero,zero_add,sub_zero]
   ring1)
 have W:√3/(4*π)*(1/2)≤∑m∈range 7,p4_w q m:=
   have f:0<π:=pi_pos
   have b:0<q:=(div_pos two_pos (by norm_num1)).trans_le d
   let ⟨c1,l,c3,c4,c5,Z,Y,_⟩:=p4_ac
   by
   rw[show ∑m∈range 7,p4_w q m=√3/(4*π)*(q+q^2+q^4*(1/2-q/5-2*q^3/7))by
    simp only[sum_range_succ,Finset.range_zero,sum_empty];rw[p4_w,p4_w,p4_w,p4_w,p4_w,p4_w,p4_w,p4_5
     1,p4_5 2,p4_5 3,p4_5 4,p4_5 5,p4_5 6,p4_5 7,c1,l,c3,c4,c5,Z,Y];push_cast;norm_num1;ring1]
   refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sqrt_nonneg 3) (mul_nonneg (by norm_num1) f.le))
   have R:q≤1:=c.trans (by norm_num1)
   have br:0≤1/2-q/5-2*q^3/7:=
    (by norm_num1:(0:ℝ)≤1/2-14/25/5-2*(14/25)/7).trans
     (sub_le_sub (sub_le_sub_left (div_le_div_of_nonneg_right c (by norm_num1)) _)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
       ((pow_le_pow_of_le_one b.le R (by norm_num1)).trans ((pow_one q).trans_le c))
       two_pos.le) (by norm_num1)))
   have Q:(4/25:ℝ)≤q^2:=by
    rw[show(4/25:ℝ)=2/5*(2/5)by norm_num1,sq];exact mul_le_mul d d (by norm_num1) b.le
   have N:(1/2:ℝ)≤q+q^2:=(by norm_num1:(1/2:ℝ)≤2/5+4/25).trans (add_le_add d Q)
   exact N.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg b.le 4) br))
 have K:=(abs_le.mp (show Summable (fun k=>p4_w q (k+7))∧ |∑' k,p4_w q (k+7)| ≤ √3/(4*π)*(11/25)by
   set r:ℝ:=14/25;set s:=√3;have e:0<s:=sqrt_pos.mpr three_pos
   have z:0≤r:=by dsimp only[r];norm_num1
   have w:r<1:=by dsimp only[r];norm_num1
   have O:‖r‖<1:=(norm_of_nonneg z).trans_lt w;have f:0≤s/(4*π):=
    div_nonneg e.le (mul_nonneg (by norm_num1) pi_pos.le)
   have E:HasSum (fun k:ℕ=>2*((k:ℝ)+8)*r^(k+8)) (2*r^8*(r/(1-r)^2+8*(1-r)⁻¹)):=
    (((hasSum_coe_mul_geometric_of_norm_lt_one O).add
     ((hasSum_geometric_of_lt_one z w).mul_left 8)).mul_left (2*r^8)).congr_fun fun k=>by
     rw[pow_add];ring1
   have v:∀k:ℕ,‖p4_w q (k+7)‖≤s/(4*π)*(2*((k:ℝ)+8)*r^(k+8)):=fun k=>
     have j:(0:ℝ)<(k+8:ℕ):=Nat.cast_pos.mpr (Nat.succ_pos _)
     have l:0≤2*((k+8:ℕ):ℝ)^2:=mul_nonneg two_pos.le (sq_nonneg _)
     by
     rw[norm_eq_abs,p4_w,(rfl:k+7+1=k+8),abs_mul,abs_div,abs_mul,abs_of_pos (mul_pos two_pi_pos j),
      abs_of_pos (pow_pos b _),show s/(4*π)*(2*((k:ℝ)+8)*r^(k+8))=
       2*(k+8:ℕ)^2*(s/2)/(2*π*(k+8:ℕ))*r^(k+8)by
       rw[sq ((k+8:ℕ):ℝ),show 2*(((k+8:ℕ):ℝ)*(k+8:ℕ))*(s/2)/(2*π*(k+8:ℕ))=
         (k+8:ℕ)*(2*(k+8:ℕ)*(s/2))/((k+8:ℕ)*(2*π))by ring1,
        mul_div_mul_left _ _ j.ne',Nat.cast_add,Nat.cast_ofNat,div_eq_mul_inv s,
        div_eq_mul_inv _ (2*π),mul_inv (4:ℝ),mul_inv (2:ℝ),
        show(4:ℝ)⁻¹ = 2⁻¹ * 2⁻¹ by rw[←mul_inv];exact congrArg Inv.inv (by ring1)];ring1]
     have M : |Real.sin (2*π*(k+8:ℕ)/3)| ≤ s/2:=by
      rw[p4_5];split_ifs;exacts[abs_zero.trans_le (half_pos e).le,(abs_of_pos (half_pos e)).le,
       (abs_neg _).trans_le (abs_of_pos (half_pos e)).le]
     exact mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul (p4_bO (by omega)) M (abs_nonneg _) l) (mul_nonneg two_pi_pos.le j.le))
      (pow_le_pow_left₀ b.le c _) (pow_nonneg b.le _)
      (div_nonneg (mul_nonneg l (half_pos e).le) (mul_nonneg two_pi_pos.le j.le))
   have C:=E.summable.mul_left (s/(4*π));have o:=Summable.of_norm_bounded C v
   refine⟨o,((norm_tsum_le_tsum_norm o.norm).trans (o.norm.tsum_le_tsum v C)).trans ?_⟩
   rw[tsum_mul_left,E.tsum_eq]
   refine mul_le_mul_of_nonneg_left ?_ f
   dsimp only[r];norm_num1).2).1
 have f:0<√3/(4*π):=div_pos (sqrt_pos.mpr three_pos) (mul_pos (by norm_num1) pi_pos)
 have G:0<√3/(4*π)*(1/2)-√3/(4*π)*(11/25):=by
  rw[show √3/(4*π)*(1/2)-√3/(4*π)*(11/25)=√3/(4*π)*(3/50)by ring1]
  exact mul_pos f (div_pos three_pos (by norm_num1))
 have J:(∑' k,p4_w q (k+7))=(p4_A (1/3+a*I)).re - ∑m∈Finset.range 7,p4_w q m:=L.tsum_eq
 rw[T,eq_add_of_sub_eq' J.symm];rw[sub_eq_add_neg]at G;exact G.trans_le (add_le_add W K)
open Complex Real MeasureTheory Set in
private theorem p4_omp : 0 < omega11Minus :=
 have j:((1/3:ℚ):ℂ)=1/3:=by push_cast;rfl
 have k:omega11Minus=2*π* ∫y in Ioi (0:ℝ),(newform11 (1/3+y*I)).im:=by
  rw[omega11Minus,normalizedPeriod,j,integral_const_mul,←mul_assoc,show 2*(π:ℂ)*I*I=((-2*π:ℝ):ℂ)by
    push_cast;rw[mul_assoc _ I I,I_mul_I];ring1,
   im_ofReal_mul,show(∫y in Ioi (0:ℝ),newform11 (y*I)-newform11 (1/3+y*I)).im=
    ∫y in Ioi (0:ℝ),(newform11 (y*I)-newform11 (1/3+y*I)).im from
    (imCLM.integral_comp_comm (p4_ai.sub ((by norm_num1:((1/3:ℚ):ℂ)=1/3)▸p4_4 (1/3)))).symm,
   setIntegral_congr_fun measurableSet_Ioi fun _ h=>
    show(newform11 (_*I)-newform11 (1/3+_*I)).im=-(newform11 (1/3+_*I)).im by
     rw[sub_im,(p4_aI h).1,zero_sub],
   integral_neg];ring1
 have c:IntegrableOn (fun y:ℝ=>(newform11 (1/3+y*I)).im) (Ioi 0):=
  (by norm_num1:((1/3:ℚ):ℂ)=1/3)▸imCLM.integrable_comp (p4_4 (1/3))
 have d:(1/10:ℝ)≤10/99:=by norm_num1
 have l:(fun u:ℝ=>(99*u)⁻¹) '' Ioi (10/99:ℝ)=Ioo 0 (1/10):=Set.ext fun y=>⟨fun⟨u,hu,e⟩=>
   have a:10<99*u:=by
    have:=mul_lt_mul_of_pos_left (mem_Ioi.mp hu) p4_M
    rwa[mul_div_cancel₀ _ p4_M.ne']at this
   have b:=(by norm_num1:(0:ℝ)<10).trans a
   by
   exact e▸⟨inv_pos.mpr b,(one_div (10:ℝ)).symm▸inv_strictAnti₀ (by norm_num1:(0:ℝ)<10) a⟩,
   fun⟨y0,y10⟩=>⟨(99*y)⁻¹,by
    have m:99*y<99/10:=(mul_lt_mul_of_pos_left y10 p4_M).trans_eq (mul_one_div _ _)
    exact(show(10/99:ℝ)=(99/10)⁻¹ by rw[inv_div])▸inv_strictAnti₀ (mul_pos p4_M y0) m,
    by dsimp only;rw[mul_inv,inv_inv,inv_mul_cancel_left₀ p4_M.ne']⟩⟩
 have V:(0:ℝ)<10/99:=div_pos (by norm_num1:(0:ℝ)<10) p4_M
 by
 rw[k];refine mul_pos two_pi_pos ?_
 rw[← (p4_bx (by norm_num1:(0:ℝ)≤1/10) (c.mono_set Ioc_subset_Ioi_self) (c.mono_set
  (Ioi_subset_Ioi (by norm_num1:(0:ℝ)≤1/10)))).2,
  integral_Ioc_eq_integral_Ioo,←l,integral_image_eq_integral_abs_deriv_smul (f:=fun u=>(99*u)⁻¹)
   (f':=fun u=> -(99*u^2)⁻¹) (g:=fun y=>(newform11 (1/3+y*I)).im) measurableSet_Ioi
   (fun u h=>by
    have i:=V.trans (mem_Ioi.mp h);exact(((hasDerivAt_id' u).const_mul 99).inv
     (mul_pos p4_M i).ne').hasDerivWithinAt.congr_deriv
     (by rw[mul_one,neg_div,mul_pow,sq (99:ℝ),mul_assoc (99:ℝ),div_mul_cancel_left₀ p4_M.ne']))
   (fun _ _ _ _ e=>mul_left_cancel₀ p4_M.ne' (inv_inj.mp e)),
  setIntegral_congr_fun measurableSet_Ioi fun u (h:u∈Ioi (10/99:ℝ))=>
   show |-(99*u^2)⁻¹| • (newform11 (1/3+((99*u)⁻¹ : ℝ)*I)).im=(newform11 (1/3+u*I)).im by
   have p:=V.trans h;have q:=mul_pos p4_M (sq_pos_of_pos p)
   rw[smul_eq_mul,abs_neg,abs_inv,abs_of_pos q,p4_b0 p,show(99:ℂ)*u^2=((99*u^2:ℝ):ℂ)by
     push_cast;rfl,
    im_ofReal_mul,inv_mul_cancel_left₀ q.ne']]
 exact add_pos (p4_bz d le_rfl) (p4_bz le_rfl d)
open Complex Real MeasureTheory Set in
private noncomputable def p4_p (r : ℚ) : ℂ := 2*π*I* ∫y in Ioi (0:ℝ),I*newform11 (r+y*I)
open Complex MeasureTheory Set in
private theorem p4_bA (r : ℚ) : normalizedPeriod newform11 r = p4_p 0 - p4_p r := by
 simp only[normalizedPeriod,p4_p,Rat.cast_zero,zero_add,←mul_sub,integral_const_mul]
 rw[←integral_sub p4_ai (p4_4 r)]
open Complex MeasureTheory in
private theorem p4_bB (r : ℚ) (k : ℤ) : p4_p (r + k) = p4_p r :=
 congrArg (_* ·) (setIntegral_congr_fun measurableSet_Ioi fun y h=>by
  rw[Rat.cast_add,Rat.cast_intCast,add_right_comm (r:ℂ),
   p4_bk (fun _=>p4_bR) k ((p4_au r y).symm▸h)])
open Complex Real MeasureTheory Set in
private theorem p4_ar (r : ℚ) : p4_p (-r) = starRingEnd ℂ (p4_p r) := by
 have c:∀z,0<z.im→newform11 (-starRingEnd ℂ z)=starRingEnd ℂ (newform11 z):=fun z a=>
   (p4_G _ (show 0<(-starRingEnd ℂ z).im by rw[neg_im,conj_im,neg_neg];exact a)).unique
    ((conjCLE.toContinuousLinearMap.hasSum (p4_G z a)).congr_fun fun _=>by
     change _=starRingEnd ℂ _;rw[map_mul,map_intCast,←exp_conj]
     refine congrArg (_*cexp ·) ?_
     simp only[map_mul,map_ofNat,conj_ofReal,conj_I,map_natCast];ring1)
 have b:∀w:ℂ,2*(π:ℂ)*I*(I*w)=((-2*π:ℝ):ℂ)*w:=fun w=>by
  push_cast;linear_combination 2*(π:ℂ)*w*I_sq
 simp only[p4_p,integral_const_mul,b,map_mul,conj_ofReal]
 rw[show starRingEnd ℂ (∫y in Ioi (0:ℝ),newform11 (r+y*I))=
  ∫y in Ioi (0:ℝ),starRingEnd ℂ (newform11 (r+y*I)) from
  (conjCLE.toContinuousLinearMap.integral_comp_comm (p4_4 r)).symm]
 exact congrArg (_* ·) (setIntegral_congr_fun measurableSet_Ioi fun y h=>by
  rw[←c _ ((p4_au r y).symm▸h),Rat.cast_neg,map_add,map_ratCast,map_mul,conj_ofReal,conj_I,mul_neg,
   neg_add,neg_neg])
open Complex Real MeasureTheory Set in
private theorem p4_aL : p4_p 0 = -(1 / 5 : ℂ) * omega11Plus :=
 have a:(∫y in Ioi (0:ℝ),newform11 (y*I))=((∫y in Ioi (0:ℝ),(newform11 (y*I)).re:ℝ):ℂ):=
  Complex.ext ((reCLM.integral_comp_comm p4_ai).symm.trans (ofReal_re _).symm) (by
   rw[ofReal_im,show(∫y in Ioi (0:ℝ),newform11 (y*I)).im=
    ∫y in Ioi (0:ℝ),(newform11 (y*I)).im from(imCLM.integral_comp_comm p4_ai).symm]
   exact setIntegral_eq_zero_of_forall_eq_zero fun _ h=>(p4_aI h).1)
 by
 simp only[p4_p,Rat.cast_zero,zero_add,integral_const_mul];rw[a,omega11Plus,←mul_assoc,
  mul_assoc (2*(π:ℂ)),I_mul_I,ofReal_mul,ofReal_mul,ofReal_ofNat];ring1
open Complex MeasureTheory Set in
private theorem p4_a2 (r : ℚ) {b} (c : ℂ) (d : 0 < b) :
  IntegrableOn (fun y : ℝ => c * newform11 (r + ((b * y : ℝ) : ℂ) * I)) (Ioi 0) ∧
   (∫ y in Ioi (0 : ℝ), c * newform11 (r + ((b * y : ℝ) : ℂ) * I)) =
    c * (b⁻¹ : ℝ) * ∫ y in Ioi (0 : ℝ), newform11 (r + y * I) :=
 let g (y:ℝ):=newform11 (r+y*I)
 have f:Integrable (fun y:ℝ=>indicator (Ioi (0:ℝ)) g (b*y)):=
  (integrable_comp_mul_left_iff _ d.ne').mpr
   ((integrable_indicator_iff measurableSet_Ioi).mpr (p4_4 r))
 by
 refine⟨((integrable_indicator_iff measurableSet_Ioi).mp (f.congr
  (Filter.Eventually.of_forall fun y=>by
   dsimp only
   by_cases a:y∈Ioi (0:ℝ)
   · rw[indicator_of_mem (show b*y∈Ioi 0 from mul_pos d a),indicator_of_mem a]
   · rw[indicator_of_notMem fun h:b*y∈Ioi 0=>a ((mul_pos_iff_of_pos_left d).mp h),
      indicator_of_notMem a]))).const_mul c,?_⟩
 rw[integral_const_mul,mul_assoc];refine congrArg (c* ·) ?_
 have e:=integral_comp_mul_left_Ioi g 0 d
 rw[mul_zero,real_smul]at e;exact e
open Complex MeasureTheory Set in
private theorem p4_b1 : p4_p (1 / 2) = (4 / 5 : ℂ) * omega11Plus :=
 have a:(0:ℝ)<2⁻¹ := inv_pos.mpr two_pos
 let ⟨f,q⟩:=p4_a2 0 2 two_pos
 let ⟨e,p⟩:=p4_a2 0 2⁻¹ a
 let ⟨k,o⟩:=p4_a2 (1/2) 2⁻¹ a
 have i:((1/2:ℚ):ℂ)=2⁻¹ := by rw[Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,one_div]
 by
 have m:(∫y in Ioi (0:ℝ),((2:ℂ)*newform11 ((0:ℚ)+((2*y:ℝ):ℂ)*I)+
   (2:ℂ)⁻¹ * newform11 ((0:ℚ)+((2⁻¹ * y:ℝ):ℂ)*I)+(2:ℂ)⁻¹ * newform11 ((1/2:ℚ)+((2⁻¹ * y:ℝ):ℂ)*I)))=
   -2* ∫y in Ioi (0:ℝ),newform11 ((0:ℚ)+y*I):=by
  rw[←integral_const_mul];refine setIntegral_congr_fun measurableSet_Ioi fun y l=> ?_
  have g:=p4_8 l;have b:=(p4_bv two_pos _ g).unique (((p4_G _ g).mul_left (-2)).congr_fun fun n=>by
   have h:=p4_aq Nat.prime_two (by norm_num1) n;rw[p4_ac.2.1]at h
   dsimp only;rw[←mul_assoc (-2:ℂ)];by_cases v:2∣n
   · rw[if_pos v]at h ⊢;have c:=congrArg (Int.cast (R:=ℂ)) h;push_cast at c ⊢;rw[c]
   · rw[if_neg v,add_zero]at h ⊢;rw[h];push_cast;rfl)
  rw[p4_v,p4_B,Nat.cast_ofNat,show Finset.range 2={0,1} from rfl,Finset.sum_pair zero_ne_one,
   Nat.cast_zero,Nat.cast_one,add_zero]at b
  simp only[Rat.cast_zero,zero_add,i];rw[←b]
  simp only[ofReal_mul,ofReal_inv,ofReal_ofNat,div_eq_mul_inv,mul_assoc,
   show(2:ℂ)⁻¹*(y*I)=y*(I*2⁻¹)by ring1,show(2:ℂ)⁻¹+y*(I*2⁻¹)=(y*I+1)*2⁻¹ by ring1];ring1
 have d:=(m.symm.trans (integral_add (f.add e) k)).trans (congrArg (· + _) (integral_add f e))
 rw[q,p,o,inv_inv,ofReal_inv,ofReal_ofNat]at d;have j:(∫y in Ioi (0:ℝ),newform11 ((1/2:ℚ)+y*I))=
   -4* ∫y in Ioi (0:ℝ),newform11 ((0:ℚ)+y*I):=by linear_combination -d
 rw[show p4_p (1/2)=-4*p4_p 0 by
  simp only[p4_p,integral_const_mul,j];ring1,p4_aL];ring1
open Real in
private theorem p4_b2 : ∃ M : ℝ, 0 < M ∧ ∀ w, 0 < w.im → w.im * ‖newform11 w‖ ≤ M := by
 rcases p4_aY p4_X with⟨C,hC,Cb⟩;refine⟨C,hC,fun w o=> ?_⟩
 have hs:∀z,1/22≤z.im→z.im*‖newform11 z‖≤C:=fun z j=>
  have m:=p4_X.le.trans j
  have l:z.im≤rexp (2*π*z.im):=
   ((le_mul_of_one_le_left m (one_le_mul_of_one_le_of_one_le one_le_two
    (one_le_two.trans two_le_pi))).trans (le_add_of_nonneg_right zero_le_one)).trans
    (add_one_le_exp _)
  by
  refine(mul_le_mul l (Cb z j) (norm_nonneg _) (exp_nonneg _)).trans_eq ?_
  rw[p4_a,mul_left_comm _ C,←Real.exp_add,show 2*π*z.im+-2*π*z.im=0 by ring1,Real.exp_zero,mul_one]
 have k:∀g,InGamma0 11 g→∀z,0<z.im→
   (moebiusAct g z).im*‖newform11 (moebiusAct g z)‖=z.im*‖newform11 z‖:=fun g b z h=>by
  have e:=p4_E b h;rw[slashTwo]at e;have i:=pow_ne_zero 2 (norm_ne_zero_iff.mpr (p4_I (p4_l b.1) h))
  have p:‖newform11 (moebiusAct g z)‖=‖(g 1 0:ℂ)*z+g 1 1‖^2*‖newform11 z‖:=by
   have c:=congrArg norm e;rw[norm_mul,p4_ae,norm_inv,norm_pow]at c
   rw[←c,←mul_assoc,mul_inv_cancel₀ i,one_mul]
  rw[p4_aC,show p4_j g=1 from b.1,Int.cast_one,one_mul,p,div_eq_mul_inv,mul_comm z.im,mul_assoc,
   mul_left_comm z.im,inv_mul_cancel_left₀ i]
 rcases p4_bl o with⟨g,v,b,a,rfl⟩ | ⟨h,r,v,hh,a,rfl⟩
 · rw[k g b v (p4_6.trans_le a)];exact hs v ((by norm_num1:(1/22:ℝ)≤1/2).trans a)
 · have d:=p4_6.trans_le a;rw[k h hh _ (p4_N (p4_l (p4_o r)) d)];have f:=congrArg norm (p4_bi r d)
   rw[slashTwo,p4_b,p4_c,Int.cast_one,one_mul,norm_mul,p4_ae,norm_inv,norm_pow,norm_mul,norm_neg,
    one_div,norm_inv,Complex.norm_ofNat]at f
   have v2:‖v+(r:ℂ)‖^2≠0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr (p4_C ((p4_T v r).symm▸d)))
   have n:1/22≤((v+(r:ℂ))/11).im:=by
    rw[p4_ak,p4_T,(by norm_num1:(1/22:ℝ)=(1/2)/11)];exact div_le_div_of_nonneg_right a p4_q.le
   refine(hs ((v+r)/11) n).trans_eq' ?_
   rw[p4_ak,p4_T,p4_aC,show p4_j (mat2 0 (-1) 1 r)=1 from p4_o r,Int.cast_one,one_mul,p4_b,p4_c,
    Int.cast_one,one_mul,div_eq_mul_inv v.im,mul_assoc,←f];ring1
open MeasureTheory Set Filter in
private theorem p4_b3 {F : ℝ → ℂ} (c : IntegrableOn F (Ioi 0)) {a : ℝ → ℝ}
  (b : ∀ {t : ℝ}, 0 < t → 0 < a t) (d : Tendsto a atTop (nhds 0)) :
  Tendsto (fun t : ℝ => ∫ u in Ioi (a t), F u) atTop (nhds (∫ u in Ioi (0 : ℝ), F u)) := by
 simp only[←integral_indicator measurableSet_Ioi]
 exact tendsto_integral_filter_of_dominated_convergence (fun u:ℝ=>‖indicator (Ioi (0:ℝ)) F u‖)
  (by filter_upwards [eventually_gt_atTop (0:ℝ)] with _ h
      exact((integrable_indicator_iff measurableSet_Ioi).mpr
       (c.mono_set (Ioi_subset_Ioi (b h).le))).aestronglyMeasurable)
  (by filter_upwards [eventually_gt_atTop (0:ℝ)] with t q
      refine Eventually.of_forall fun u=> ?_
      by_cases h:u∈Ioi (a t)
      · rw[indicator_of_mem h,indicator_of_mem (show u∈Ioi 0 from(b q).trans h)]
      · rw[indicator_of_notMem h,norm_zero];exact norm_nonneg _)
  ((integrable_indicator_iff measurableSet_Ioi).mpr c).norm
  (Eventually.of_forall fun u=>tendsto_const_nhds.congr' (by
   by_cases h:u∈Ioi (0:ℝ)
   · filter_upwards [d.eventually (gt_mem_nhds h)] with _ (q:u∈Ioi _)
     rw[indicator_of_mem h,indicator_of_mem q]
   · filter_upwards [eventually_gt_atTop (0:ℝ)] with _ q
     rw[indicator_of_notMem h,indicator_of_notMem fun l:u∈Ioi _=>h ((b q).trans l)]))
open Complex Real MeasureTheory Set Filter in
private theorem p4_bC {g} (o : IsSL2Z g) :
  Tendsto (fun t : ℝ => 2 * (π : ℂ) * I * p4_A (moebiusAct g (t * I))) atTop
   (nhds (if g 1 0 = 0 then 0 else -p4_p ((g 0 0 : ℚ) / g 1 0))) :=
 let a:=g 0 0
 let b:=g 0 1
 let c:=g 1 0
 let d:=g 1 1
 have G:a*d-b*c=1:=o
 by
 split_ifs with c0
 · rcases p4_ah 1 zero_lt_one p4_aJ fun j h=>by
    rw[show j=0 by omega,p4_R,if_pos rfl] with⟨C,_,Cb⟩
   have J:=(squeeze_zero_norm' (a:=fun t:ℝ=>C*rexp (-2*π*t)) (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t i
    have im:(moebiusAct g (t*I)).im=t:=by
     rcases p4_aV o c0 with e | e
     · rw[e,p4_1,p4_T,p4_x]
     · rw[e,p4_V];simp only[moebiusAct,p4_e,p4_f,p4_b,p4_c,mul_one,mul_zero,add_zero,zero_add,
        Int.cast_neg,Int.cast_one,Int.cast_zero,zero_mul,div_neg,div_one,
        neg_add,neg_mul,one_mul,neg_neg,add_im,neg_im,intCast_im,neg_zero,add_zero,p4_x]
    have N:=Cb (moebiusAct g (t*I)) (im.symm▸i)
    rwa[Nat.cast_one,one_mul,im]at N) (p4_aw C)).const_mul (2*(π:ℂ)*I)
   rwa[mul_zero]at J
 · set r:ℚ:=(a:ℚ)/c;have A:(c:ℝ)≠0:=Int.cast_ne_zero.mpr c0
   have B:=sq_pos_of_ne_zero A;let k (t:ℝ):=moebiusAct g (t*I);let f (t:ℝ):=t/((c:ℝ)^2*t^2+(d:ℝ)^2)
   have z:∀t:ℝ,‖(c:ℂ)*(t*I)+d‖^2=(c:ℝ)^2*t^2+(d:ℝ)^2:=fun t=>by
    simp only[Complex.sq_norm,normSq_apply,add_re,add_im,mul_re,mul_im,intCast_re,intCast_im,
     ofReal_re,ofReal_im,I_re,I_im];ring1
   have y:∀{t:ℝ},0<t→0<(c:ℝ)^2*t^2+(d:ℝ)^2:=fun h=>
    add_pos_of_pos_of_nonneg (mul_pos B (sq_pos_of_pos h)) (sq_nonneg _)
   have l:∀{t:ℝ},0<t→0<f t:=fun h=>div_pos h (y h)
   rcases p4_b2 with⟨M,_,Mb⟩
   have K:(a:ℝ)*d-b*c=1:=by exact_mod_cast G
   have L:Tendsto (fun t=>p4_A (k t)-p4_A (r+f t*I)) atTop (nhds 0):=
    squeeze_zero_norm' (a:=fun t:ℝ=>M* |(d:ℝ)| / |(c:ℝ)| * t⁻¹) (by
     filter_upwards [eventually_gt_atTop (0:ℝ)] with t i
     have m:=l i;have n:=y i;have p:(k t).im=f t:=by
      rw[p4_aC,show p4_j g=1 from o,Int.cast_one,one_mul,p4_x,z t]
     refine(Convex.norm_image_sub_le_of_norm_deriv_le (s:={u:ℂ | f t≤u.im})
      (fun u (hu:f t≤u.im)=>(p4_aK (m.trans_le hu)).differentiableAt)
      (fun u (hu:f t≤u.im)=>by
       rw[(p4_aK (m.trans_le hu)).deriv,le_div_iff₀' m]
       exact(mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (Mb u (m.trans_le hu)))
      (convex_halfSpace_im_ge (f t))
      (p4_au r (f t)).ge p.ge).trans_eq ?_
     have E:k t-((r:ℂ)+f t*I)=(((k t).re-r:ℝ):ℂ):=
      Complex.ext (by rw[sub_re,add_re,ratCast_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,
       mul_zero,mul_one,sub_zero,add_zero,ofReal_re])
       (by rw[sub_im,p,p4_au,sub_self,ofReal_im])
     have F:(k t).re-r=-(d:ℝ)/(c*((c:ℝ)^2*t^2+(d:ℝ)^2)):=by
      change(((a:ℂ)*(t*I)+b)/((c:ℂ)*(t*I)+d)).re-_=_
      rw[div_re,←Complex.sq_norm,z t,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
      simp only[add_re,add_im,mul_re,mul_im,intCast_re,intCast_im,ofReal_re,ofReal_im,I_re,I_im,
       mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add]
      rw[←add_div,div_sub_div _ _ n.ne' A,mul_comm ((c:ℝ)^2*t^2+(d:ℝ)^2) (c:ℝ)]
      exact congrArg (fun x:ℝ=>x/((c:ℝ)*((c:ℝ)^2*t^2+(d:ℝ)^2)))
       (show((b:ℝ)*d+a*t*(c*t))*c-(c^2*t^2+d^2)*a=-d by
        linear_combination -(d:ℝ)*K)
     rw[E,norm_real,Real.norm_eq_abs,F,abs_div,abs_neg,abs_mul,abs_of_pos n];dsimp only[f]
     rw[div_div_eq_mul_div,mul_comm |(c:ℝ)|,←div_div,mul_div_right_comm M,mul_assoc (M/t),
      ←mul_div_assoc,mul_div_cancel₀ _ n.ne'];ring1)
     (by simpa only[mul_zero] using tendsto_inv_atTop_zero.const_mul (M* |(d:ℝ)| / |(c:ℝ)|))
   have D:Tendsto f atTop (nhds 0):=squeeze_zero_norm' (a:=fun t:ℝ=>((c:ℝ)^2)⁻¹ * t⁻¹)
     (by filter_upwards [eventually_gt_atTop (0:ℝ)] with t i
         rw[Real.norm_of_nonneg (l i).le]
         exact(div_le_div_of_nonneg_left i.le (mul_pos B (sq_pos_of_pos i))
          (le_add_of_nonneg_right (sq_nonneg _))).trans_eq
          (by rw[sq t,←mul_assoc,←div_div,div_right_comm,div_self i.ne',one_div,mul_inv]))
     (by simpa only[mul_zero] using tendsto_inv_atTop_zero.const_mul (((c:ℝ)^2)⁻¹))
   have q:=ofReal_ratCast r;have H:Tendsto (fun t=>p4_A (r+f t*I)) atTop
     (nhds (-(∫u in Ioi (0:ℝ),I*newform11 (r+u*I)))):=
    (p4_b3 ((p4_4 r).const_mul I) l D).neg.congr' (by
     filter_upwards [eventually_gt_atTop (0:ℝ)] with t i
     have v:=p4_by r (l i) (q.symm▸(p4_4 r).mono_set (Ioi_subset_Ioi (l i).le))
     rw[q]at v;exact(neg_eq_iff_eq_neg.mp v).symm)
   have w:=(H.add L).congr fun t=>add_sub_cancel (p4_A (r+f t*I)) (p4_A (k t))
   rw[add_zero]at w;simpa only[p4_p,mul_neg] using w.const_mul (2*(π:ℂ)*I)
private noncomputable def p4_d (g : Matrix (Fin 2) (Fin 2) ℤ) : ℂ :=
 (if g 1 1=0 then 0 else p4_p ((g 0 1:ℚ)/g 1 1)) - if g 1 0=0 then 0 else p4_p ((g 0 0:ℚ)/g 1 0)
open Complex Real Set intervalIntegral in
private theorem p4_bD {A} (c : IsSL2Z A) {T : ℝ} (j : 1 ≤ T) :
  2 * (π : ℂ) * I * p4_A (moebiusAct A (T * I)) -
   2 * (π : ℂ) * I * p4_A (moebiusAct A ((1 : ℝ) * I)) =
   ∫ t in (1 : ℝ)..T, 2 * (π : ℂ) * I * (I * slashTwo newform11 A (t * I)) :=
 have d:∀s∈uIcc 1 T,0<((s:ℂ)*I).im:=fun _ m=>p4_8 (zero_lt_one.trans_le ((Set.uIcc_of_le j▸m).1))
 have l:(A 0 0:ℂ)*A 1 1-A 0 1*A 1 0=1:=by exact_mod_cast c
 by
 have i:∀t∈uIcc 1 T,HasDerivAt (fun s:ℝ=>2*(π:ℂ)*I*p4_A (moebiusAct A (s*I)))
    (2*(π:ℂ)*I*(I*slashTwo newform11 A (t*I))) t:=fun t h=>by
  have f:=d t h;have g:=((ofRealCLM.hasDerivAt (x:=t)).mul_const I).congr_deriv (one_mul I)
  have k:HasDerivAt (fun s:ℝ=>moebiusAct A (s*I)) (I*((A 1 0:ℂ)*(t*I)+A 1 1)^(-2:ℤ)) t:=
   (((g.const_mul _).add_const _).div ((g.const_mul _).add_const _) (p4_I (p4_l c) f)).congr_deriv
    (by rw[p4_ae,←div_eq_mul_inv];exact congrArg (· / _) (by linear_combination I*l))
  exact(((p4_aK (p4_N (p4_l c) f)).comp t k).const_mul _).congr_deriv
   (congrArg (_* ·) (by dsimp only[slashTwo];ring1))
 have e:∀a b,ContinuousOn (fun s:ℝ=>(a:ℂ)*(s*I)+b) (uIcc 1 T):=
  fun _ _=>(continuousOn_const.mul (continuous_ofReal.continuousOn.mul continuousOn_const)).add
   continuousOn_const
 exact(integral_eq_sub_of_hasDerivAt i ((continuousOn_const.mul (continuousOn_const.mul
  (((e _ _).zpow₀ (-2) fun _ m=>Or.inl (p4_I (p4_l c) (d _ m))).mul
   (p4_3.continuousOn.comp ((e _ _).div (e _ _) fun _ m=>p4_I (p4_l c) (d _ m))
    fun _ m=>p4_N (p4_l c) (d _ m))))).intervalIntegrable)).symm
open Complex Real Filter in
private theorem p4_ad {a b} (l : IsSL2Z a) (c : IsSL2Z b)
  (j : (11 : ℤ) ∣ (a 1 0 * b 1 1 - a 1 1 * b 1 0)) : p4_d a = p4_d b := by
 rcases j with⟨k,i⟩
 simpa only[mul_assoc,p4_an c,p4_aB] using(fun{h g} (hh:InGamma0 11 h) (hg:IsSL2Z g)=>show p4_d
  (h*g)=p4_d g by
   let L (A:Matrix (Fin 2) (Fin 2) ℤ):=(if A 1 0=0 then 0 else -p4_p ((A 0 0:ℚ)/A 1 0)) -
     2*π*I*p4_A (moebiusAct A ((1:ℝ)*I))
   have e:∀A,IsSL2Z A→L (h*A)=L A:=fun A hA=>tendsto_nhds_unique
    ((p4_bC (p4_s hh.1 hA)).sub_const _) (((p4_bC hA).sub_const _).congr' (by
     filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
     rw[p4_bD hA hT,p4_bD (p4_s hh.1 hA) hT];exact intervalIntegral.integral_congr fun t m=>by
      rw[p4_aD hA (fun _=>p4_E hh) (p4_8 (zero_lt_one.trans_le ((Set.uIcc_of_le hT▸m).1)))]))
   have S:IsSL2Z (mat2 0 (-1) 1 0):=p4_g rfl;have d:∀A,p4_d A=L A-L (A*mat2 0 (-1) 1 0):=fun A=>by
    have f:moebiusAct (A*mat2 0 (-1) 1 0) I=moebiusAct A I:=by
     rw[←p4_ab A (p4_l S) (I_im.symm▸zero_lt_one),p4_aU,neg_div,one_div,inv_I,neg_neg]
    simp only[L,ofReal_one,one_mul,f,p4_d,p4_i,p4_e,p4_b,mul_zero,mul_one,zero_add]
    split_ifs<;>ring1
   rw[d (h*g),d g,mul_assoc,e g hg,e _ (p4_s hg S)]) (h:=a*p4_y b)
  ⟨p4_s l (p4_ag c),k,by
   simp only[p4_i,p4_y,p4_e,p4_b,Nat.cast_ofNat];rw[←i];ring1⟩ c
private theorem p4_a3 (d : ℤ) : p4_d (mat2 0 (-1) 1 (-d)) = starRingEnd ℂ (p4_d (mat2 0 (-1) 1 d))
 := by
 simp only[p4_d,p4_e,p4_f,p4_b,p4_c,one_ne_zero,↓reduceIte,Int.cast_zero,zero_div,Int.cast_neg,
  Int.cast_one,neg_eq_zero,map_sub,←p4_ar 0,neg_zero]
 refine congrArg (· - _) ?_
 split_ifs
 · exact(map_zero _).symm
 · rw[←p4_ar];exact congrArg p4_p (by ring1)
open Complex in
private theorem p4_bE : p4_d (mat2 1 0 0 1) = -(1 / 5 : ℂ) * omega11Plus ∧
  p4_d (mat2 0 (-1) 1 2) = omega11Plus ∧
  p4_d (mat2 0 (-1) 1 3) = (1 / 2 : ℂ) * omega11Plus + I * omega11Minus ∧
  p4_d (mat2 0 (-1) 1 4) = -(1 / 2 : ℂ) * omega11Plus + I * omega11Minus ∧
  p4_d (mat2 0 (-1) 1 5) = -omega11Plus ∧ p4_d (mat2 0 (-1) 1 6) = -omega11Plus :=
 let d:ℂ:=(omega11Plus:ℂ)
 let l:ℂ:=(omega11Minus:ℂ)
 have c:∀{a b},IsSL2Z a→IsSL2Z b→(a 1 0*b 1 1-a 1 1*b 1 0)%11=0→
   p4_d a=p4_d b:=fun a b h=>p4_ad a b (Int.dvd_of_emod_eq_zero h)
 have e:∀g,p4_d g+p4_d (g*mat2 0 (-1) 1 0)=0:=fun g=>by
  simp only[p4_d,p4_i,p4_e,p4_f,p4_b,p4_c,mul_zero,mul_one,mul_neg,add_zero,zero_add,neg_eq_zero,
   Int.cast_neg,neg_div_neg_eq];ring1
 have f:p4_d (mat2 0 (-1) 1 6)=-d:=by
  rw[c (p4_o 6) (p4_g (rfl:(1:ℤ)*1-0*2=1)) rfl]
  simp only[p4_d,p4_e,p4_f,p4_b,p4_c,one_ne_zero,(by norm_num1:(2:ℤ)≠0),↓reduceIte,Int.cast_zero,
   Int.cast_one,Int.cast_ofNat,zero_div,p4_aL,p4_b1,d];ring1
 have i:p4_d (mat2 0 (-1) 1 5)=-d:=by
  rw[c (p4_o 5) (p4_o (-6)) rfl,p4_a3,f,map_neg,conj_ofReal]
 have j:p4_d (mat2 0 (-1) 1 2)=d:=by
  have h:=e (mat2 0 (-1) 1 5);rw[c (p4_s (p4_o 5) (p4_g rfl)) (p4_o 2) rfl,i]at h
  exact(neg_add_eq_zero.mp h).symm
 have hs:=e (mat2 0 (-1) 1 4)
 by
 rw[c (p4_s (p4_o 4) (p4_g rfl)) (p4_o (-3)) rfl,p4_a3]at hs
 have k:p4_d (mat2 0 (-1) 1 3)+p4_d (mat2 0 (-1) 1 4)=2*I*l:=by
  have q:(p4_p 0).im=0:=by
   rw[p4_aL,show -(1/5:ℂ)=((-5⁻¹ : ℝ):ℂ)by push_cast;ring1,im_ofReal_mul,ofReal_im,mul_zero]
  rw[show p4_d (mat2 0 (-1) 1 4)=-starRingEnd ℂ (p4_d (mat2 0 (-1) 1 3))
   from eq_neg_of_add_eq_zero_left hs]
  have p:(p4_d (mat2 0 (-1) 1 3)).im=omega11Minus:=by
   simp only[p4_d,p4_e,p4_f,p4_b,p4_c,(by norm_num1:(3:ℤ)≠0),one_ne_zero,↓reduceIte,Int.cast_neg,
    Int.cast_one,Int.cast_ofNat,Int.cast_zero,zero_div,neg_div,
    p4_ar,sub_im,conj_im,q,sub_zero,zero_sub,omega11Minus,p4_bA]
  rw[←sub_eq_add_neg,sub_conj,p];simp only[l,ofReal_mul,ofReal_ofNat];ring1
 have m:p4_d (mat2 0 (-1) 1 4)+p4_d (mat2 0 (-1) 1 4*mat2 1 (-1) 1 0)+
   p4_d (mat2 0 (-1) 1 4*mat2 0 1 (-1) 1)=0:=by
  simp only[p4_d,p4_i,p4_e,p4_f,p4_b,p4_c,mul_zero,mul_one,mul_neg,add_zero,zero_add,neg_eq_zero,
   Int.cast_neg,div_neg,neg_div,neg_neg];norm_num1;ring1
 rw[c (p4_s (p4_o 4) (p4_g rfl)) (p4_o 2) rfl,c (p4_s (p4_o 4) (p4_g rfl)) (p4_o (-4)) rfl,p4_a3,
  j]at m
 have n:=congrArg (starRingEnd ℂ) hs
 simp only[map_add,conj_conj,map_zero]at n
 have o:p4_d (mat2 0 (-1) 1 3)-p4_d (mat2 0 (-1) 1 4)=d:=by linear_combination -m+n
 exact⟨by simp only[p4_d,p4_f,p4_b,p4_c,one_ne_zero,↓reduceIte,Int.cast_zero,
  zero_div,sub_zero,p4_aL],j,by linear_combination (k+o)/2,by linear_combination (k-o)/2,i,f⟩
private theorem p4_bF (a : ℤ) (ha : 1 ≤ a) :
  normalizedPeriod newform11 ((5 : ℤ) / (5 * a + 2 : ℤ)) =
   p4_d (mat2 1 0 a 1) + p4_d (mat2 2 (-1) (2 * a + 1) (-a)) +
    p4_d (mat2 5 2 (5 * a + 2) (2 * a + 1)) := by
 simp only[p4_bA,p4_d,p4_e,p4_f,p4_b,p4_c,show a≠0 by omega,
  show 2*a+1≠0 by omega,show 5*a+2≠0 by omega,show -a≠0 by omega,
  one_ne_zero,↓reduceIte,Int.cast_zero,zero_div,Int.cast_neg,neg_div_neg_eq];ring1
open Complex in
private theorem p4_bG (k : ℤ) (hk : 0 ≤ k) :
  normalizedPeriod newform11 (cuspRational gamma11 * (11 : ℚ) ^ k) =
   (-(5 : ℂ) / 2) * omega11Plus + (-1 : ℂ) ^ k.toNat * I * omega11Minus := by
 rcases p4_bE with⟨_,_,_,d,c,b⟩
 have a:normalizedPeriod newform11 (5/12)=(-(5:ℂ)/2)*omega11Plus+I*omega11Minus:=by
  have h:=p4_bF 2 (by norm_num1);norm_num1 at h
  rw[h,p4_ad (p4_g (rfl:(1:ℤ)*1-0*2=1)) (p4_o 6) ⟨1,rfl⟩,p4_ad (p4_g (rfl:(2:ℤ)*-2- -1*5=1)) (p4_o
   4) ⟨2,rfl⟩,
   p4_ad (p4_g (rfl:(5:ℤ)*5-2*12=1)) (p4_o 5) ⟨5,rfl⟩,b,d,c];ring1
 set n:=k.toNat;rw[(by rw[cuspRational,gamma11,p4_f,p4_c];norm_num1:cuspRational gamma11=5/12),
  show k=(n:ℤ)by omega,zpow_natCast]
 rcases dvd_trans (⟨1,rfl⟩:(12:ℤ)∣11 - -1) (sub_dvd_pow_sub_pow (11:ℤ) (-1) n) with⟨m,f⟩
 have e:(11:ℚ)^n=(-1)^n+12*m:=by exact_mod_cast eq_add_of_sub_eq' f
 rw[e];rcases n.even_or_odd with s | s
 · rw[s.neg_one_pow,s.neg_one_pow,show(5/12:ℚ)*(1+12*m)=5/12+(5*m:ℤ)by
    push_cast;ring1,p4_bA,p4_bB,←p4_bA,a,one_mul]
 · rw[s.neg_one_pow,s.neg_one_pow,show(5/12:ℚ)*(-1+12*m)=-(5/12)+(5*m:ℤ)by
    push_cast;ring1,p4_bA,p4_bB,p4_ar,(neg_zero (G:=ℚ)▸p4_ar 0:p4_p 0=_),←map_sub,←p4_bA,a]
   simp only[map_add,map_mul,map_neg,map_div₀,map_ofNat,conj_ofReal,conj_I];ring1
open Complex in
private theorem p4_bH (k : ℤ) (hk : k < 0) :
  normalizedPeriod newform11 (cuspRational gamma11 * (11 : ℚ) ^ k) =
   ((13 : ℂ) / 10) * omega11Plus + I * omega11Minus :=
 let ⟨f,e,d,_,_,_⟩:=p4_bE
 let m:=(-k).toNat
 have b:m≠0:=by omega
 let ⟨t,h⟩:=dvd_trans (⟨2,rfl⟩:(5:ℤ)∣11-1) (sub_dvd_pow_sub_pow (11:ℤ) 1 m)
 let a:ℤ:=2+12*t
 have c:12*(11:ℤ)^m=5*a+2:=by rw[one_pow]at h;omega
 have n:1≤a:=by
  have:(11:ℤ)≤11^m:=le_self_pow₀ (by norm_num1) b;omega
 let ⟨s,hs⟩:=(c▸dvd_mul_of_dvd_right (dvd_pow_self (11:ℤ) b) 12:(11:ℤ)∣(5*a+2))
 have g:cuspRational gamma11*(11:ℚ)^k=(5:ℤ)/(5*a+2:ℤ):=by
  rw[(by rw[cuspRational,gamma11,p4_f,p4_c];norm_num1:cuspRational
         gamma11=5/12),show k=-(m:ℤ)by omega,zpow_neg,zpow_natCast,div_eq_mul_inv,mul_assoc,
   ←mul_inv,show(12:ℚ)*11^m=(5*a+2:ℤ)by exact_mod_cast c,←div_eq_mul_inv,Int.cast_ofNat]
 by
 have l:p4_d (mat2 1 0 a 1)=p4_d (mat2 0 (-1) 1 3):=
  p4_ad (p4_g (by ring1)) (p4_o 3) ⟨3*(9*s-4*a-2)+1,by
   change a*3-1*1=_;omega⟩
 have j:p4_d (mat2 2 (-1) (2*a+1) (-a))=p4_d (mat2 0 (-1) 1 2):=
  p4_ad (p4_g (by ring1)) (p4_o 2) ⟨5*(9*s-4*a-2)+2,by
   change(2*a+1)*2 - -a*1=_;omega⟩
 have i:p4_d (mat2 5 2 (5*a+2) (2*a+1))=p4_d (mat2 1 0 0 1):=
  p4_ad (p4_g (by ring1)) (p4_g rfl) ⟨s,by change(5*a+2)*1-(2*a+1)*0=_;omega⟩
 rw[g,p4_bF a n,l,j,i,d,e,f];ring1
open Complex in
private theorem p4_t21 : InGamma1 11 gamma11 ∧
  (∀ k : ℤ, 0 ≤ k → normalizedPeriod newform11 (cuspRational gamma11 * (11 : ℚ) ^ k) =
   (-(5 : ℂ) / 2) * omega11Plus + (-1 : ℂ) ^ k.toNat * I * omega11Minus) ∧
  (∀ k : ℤ, k < 0 → normalizedPeriod newform11 (cuspRational gamma11 * (11 : ℚ) ^ k) =
   ((13 : ℂ) / 10) * omega11Plus + I * omega11Minus) ∧
  ∀ k : ℤ, oldformCuspPeriod newform11 11 k (cuspRational gamma11) ≠ 0 := by
 refine⟨⟨⟨p4_g rfl,5,rfl⟩,⟨2,rfl⟩,1,rfl⟩,p4_bG,p4_bH,fun k f=> ?_⟩
 have d:=(oldformCuspPeriod_integrable_and_horizontal_limit p4_aZ 11 p4_7.pos k
  (cuspRational gamma11)).2.2
 rw[f,mul_zero,mul_zero,Nat.cast_ofNat,eq_comm]at d;have a:=congrArg re d;rw[zero_re]at a
 rcases le_or_gt 0 k with c | c
 · have e:((-1:ℂ)^k.toNat*I*omega11Minus).re=0:=by
    rw[show(-1:ℂ)^k.toNat=(((-1:ℝ)^k.toNat:ℝ):ℂ)by
     push_cast;rfl,mul_assoc,re_ofReal_mul,mul_comm I,re_ofReal_mul,I_re,mul_zero,mul_zero]
   rw[p4_bG k c,add_re,e,add_zero,show -(5:ℂ)/2=((-5/2:ℝ):ℂ)by push_cast;
                                                               ring1,re_ofReal_mul,ofReal_re]at a
   exact(mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by norm_num1)) two_pos)
    p4_opp).ne a
 · rw[p4_bH k c,add_re,mul_comm I,re_ofReal_mul,I_re,mul_zero,add_zero,
    show(13:ℂ)/10=((13/10:ℝ):ℂ)by push_cast;rfl,re_ofReal_mul,ofReal_re]at a
   have b:(0:ℝ)<13:=by norm_num1
   exact(mul_pos (div_pos b (by norm_num1:(0:ℝ)<10)) p4_opp).ne' a

/-- The eta product `f_11(tau) = eta(tau)^2 * eta(11 * tau)^2` is a weight-`2` newform of exact
minimal level `11` with trivial Nebentypus modulo `11`, and both fundamental periods
`Omega_11^+ = 5 * L(f_11, 1)` and `Omega_11^- = Im(P_{f_11}(1 / 3))` are strictly positive. -/
theorem newform11_is_weight_two_newform :
    IsWeightTwoNewform 11 (trivialCharMod 11) newform11 (fun n : ℕ => (newform11Coeff n : ℂ)) ∧
      0 < omega11Plus ∧
      0 < omega11Minus := by
  exact ⟨p4_nwf, p4_opp, p4_omp⟩

/-- Refutation of the general weight-`2` newform question at level `N = p = 11` and
`gamma_11 = [[23, 5], [55, 12]]` in `Gamma_1(11)`: across all `k in Z`, the normalized oldform
period `P_{f_11}(11^k * 5 / 12)` takes only the three nonzero values
`-(5 / 2) * Omega_11^+ +- i * Omega_11^-` (`k >= 0`) and `(13 / 10) * Omega_11^+ + i * Omega_11^-`
(`k < 0`), so `int_0^{gamma_11 0} f_11(11^k * tau) dtau != 0` for every `k in Z`. -/
theorem newform11_gamma11_exact_periods_and_disproof :
    InGamma1 11 gamma11 ∧
      (∀ k : ℤ, 0 ≤ k →
        normalizedPeriod newform11 (cuspRational gamma11 * (11 : ℚ) ^ k) =
          (-(5 : ℂ) / 2) * (omega11Plus : ℂ) +
            (-1 : ℂ) ^ k.toNat * Complex.I * (omega11Minus : ℂ)) ∧
      (∀ k : ℤ, k < 0 →
        normalizedPeriod newform11 (cuspRational gamma11 * (11 : ℚ) ^ k) =
          ((13 : ℂ) / 10) * (omega11Plus : ℂ) + Complex.I * (omega11Minus : ℂ)) ∧
      ∀ k : ℤ, oldformCuspPeriod newform11 11 k (cuspRational gamma11) ≠ 0 := by
  exact p4_t21

/-- Main theorem (negative answer to MathOverflow Question 495980): there exist a rational prime
`p` splitting in `K = Q(sqrt(-3))` with prime factor `varpi`, the algebraic Hecke character `psi`
of `E : y^2 = x^3 + varpi^2 / 4`, its weight-`2` Hecke theta newform `f` of level `N >= 2` with
cubic Nebentypus on `Gamma_0(N)`, and `gamma in Gamma_1(N)` such that
`int_0^{gamma 0} f(p^k * tau) dtau != 0` for every integer `k`. -/
theorem mathoverflow_495980_disproof :
    ¬ ∀ (p N : ℕ) (varpi fcond : ℤ × ℤ) (psi : ℤ × ℤ → ℂ)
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
  intro h;have G:=heckeTheta7_gammaMinPos_all_nonzero
  obtain⟨k,hk⟩:=h 7 189 varpi7 conductor7 heckeChar7 eps7 heckeTheta7 heckeCoeff7
   (by norm_num) split_prime_seven_factors.1 heckeChar7_cm_curve_character
   heckeCoeff7_multiplicative.1 eps7_cubic_dirichlet_char.1 heckeTheta7_newform gammaMinPos G.1
  exact G.2.2 k hk

end Mathoverflow495980

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495980.main) :=
  Mathoverflow495980.mathoverflow_495980_disproof
