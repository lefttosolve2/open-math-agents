import Mathlib

/-!
https://mathoverflow.net/questions/385215

The question asks for a proof of Macdonald's conjugation identity
(3.9) in A New Class of Symmetric Functions. The coefficient field is
the rational function field in the two independent variables q and t.
A symmetric function is represented in the power-sum monomial basis.
Index i represents the power sum of degree i+1. The first N power sums
suffice for every symmetric function of degree at most N, and the
statement quantifies over all such bounds.

E is the stable normalized first Macdonald operator of (3.7).
Its constant-term expression is Haiman's Delta-prime in Macdonald
Polynomials and Geometry, equations (2.10) and (2.14).
The first product expands the shift of each power sum by
(q^(i+1)-1) times the negative power of the auxiliary variable.
The second product expands the plethystic exponential with the
positive powers. The constant term uses pairs of equal weighted
degrees. The size bounds on both exponent vectors follow from the
weighted degree of the input monomial, since each weight is positive.
Omega multiplies each power sum of degree i+1 by the signed
ratio in Macdonald's definition. Swapping q and t gives its inverse.
Already answered on MathOverflow: yes, a reference to Macdonald VI.3.
Credit: @mjkang-estrella
-/

open scoped BigOperators

namespace OMA.S_mo_385215

abbrev Parameters := FractionRing (MvPolynomial (Fin 2) ℚ)

noncomputable def parameter (i : Fin 2) : Parameters :=
  algebraMap (MvPolynomial (Fin 2) ℚ) Parameters (MvPolynomial.X i)

noncomputable def q : Parameters := parameter 0
noncomputable def t : Parameters := parameter 1

abbrev Exponents (N : ℕ) := Fin N → ℕ
abbrev SymmetricForms (N : ℕ) := Exponents N →₀ Parameters

def degree {N : ℕ} (a : Exponents N) : ℕ :=
  ∑ i : Fin N, (i.val + 1) * a i

noncomputable def powerFactor (q t : Parameters) (i : ℕ) : Parameters :=
  (-1) ^ i * (1 - q ^ (i + 1)) / (1 - t ^ (i + 1))

noncomputable def monomialFactor {N : ℕ} (s : ℕ → Parameters) (a : Exponents N) : Parameters :=
  ∏ i : Fin N, s i ^ a i

noncomputable def shiftParameter (q : Parameters) (i : ℕ) : Parameters :=
  q ^ (i + 1) - 1

noncomputable def exponentialParameter (t : Parameters) (i : ℕ) : Parameters :=
  (1 - (t⁻¹) ^ (i + 1)) / ((i + 1 : ℕ) : Parameters)

noncomputable def shiftCoefficient {N : ℕ} (q : Parameters) (a b : Exponents N) : Parameters :=
  ∏ i : Fin N, (Nat.choose (a i) (b i) : Parameters) * shiftParameter q i ^ b i

noncomputable def exponentialCoefficient {N : ℕ} (t : Parameters) (c : Exponents N) : Parameters :=
  ∏ i : Fin N, exponentialParameter t i ^ c i / (Nat.factorial (c i) : Parameters)

def exponentsOf {N m : ℕ} (b : Fin N → Fin m) : Exponents N :=
  fun i => (b i).val

noncomputable def basisTerm {N : ℕ} (q t : Parameters) (a b c : Exponents N) : SymmetricForms N := by
  classical
  exact if (∀ i, b i ≤ a i) ∧ degree b = degree c then
    Finsupp.single (fun i => a i - b i + c i)
      (shiftCoefficient q a b * exponentialCoefficient t c)
  else 0

noncomputable def basisAction {N : ℕ} (q t : Parameters) (a : Exponents N) : SymmetricForms N :=
  ∑ b : Fin N → Fin (degree a + 1), ∑ c : Fin N → Fin (degree a + 1),
    basisTerm q t a (exponentsOf b) (exponentsOf c)

noncomputable def E {N : ℕ} (q t : Parameters) : SymmetricForms N →ₗ[Parameters] SymmetricForms N :=
  Finsupp.lsum Parameters (fun a => LinearMap.smulRight LinearMap.id (basisAction q t a))

noncomputable def omega {N : ℕ} (q t : Parameters) : SymmetricForms N →ₗ[Parameters] SymmetricForms N :=
  Finsupp.lsum Parameters (fun a => LinearMap.smulRight LinearMap.id
    (Finsupp.single a (monomialFactor (powerFactor q t) a)))

theorem main : ∀ (N : ℕ) (f : SymmetricForms N), (∀ a ∈ f.support, degree a ≤ N) →
    omega q t (E q t (omega t q f)) = E t⁻¹ q⁻¹ f := by
  sorry

end OMA.S_mo_385215
