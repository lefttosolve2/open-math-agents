import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Algebraic.Basic

/-!
# When are modular forms linearly independent modulo p?

Source: https://mathoverflow.net/questions/444881

For every positive level there is a nonzero rational integer divisible by each prime
at which a defined reduction of a normalized eigenbasis is linearly dependent.
The integer can be chosen before the normalized eigenbasis, the rational prime, and the
residue place are specified. One choice is a product of nonzero constant terms of integer
polynomials, each vanishing at a Hecke eigenvalue difference that separates a pair of forms.
The space is the full $M_2(\Gamma_0(N))$. Normalized eigenforms are specified by the Fourier
coefficient formula for the simultaneous Hecke action, including the operators at primes
dividing the level and the constant coefficient.

To describe reduction, an algebraic coefficient ring inside the complex numbers contains
all coefficients of the basis. A homomorphism from that ring to a finite field of
characteristic $p$ reduces the coefficients. This includes reduction at every place
where the Fourier expansions can be reduced, and allows any finite extension containing
the reductions.
-/

namespace OMA.S_mo_444881

open scoped BigOperators

/-- The complex weight-two space at level $N$. -/
abbrev Forms (N : ℕ) :=
  ModularForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2

/-- The coefficients at the cusp at infinity, which has width one. -/
noncomputable def coefficient {N : ℕ} (f : Forms N) (m : ℕ) : ℂ :=
  PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 f)

/-- The divisors that occur in the weight-two formula for the $m$-th coefficient of
$T_n$ at level $N$. -/
def heckeDivisors (N n m : ℕ) : Finset ℕ :=
  open scoped Classical in
  n.divisors.filter (fun d => d ∣ m ∧ d.Coprime N)

/-- The simultaneous eigenform condition written on q-expansions, with $a_1=1$.
The eigenvalue of $T_n$ is $a_n$, as seen by setting $m=1$. -/
def IsNormalizedEigenform {N : ℕ} (f : Forms N) : Prop :=
  coefficient f 1 = 1 ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ,
      (∑ d ∈ heckeDivisors N n m, (d : ℂ) * coefficient f (n / d * (m / d))) =
        coefficient f n * coefficient f m

/-- Coefficientwise reduction of a q-expansion along a residue homomorphism. -/
noncomputable def reducedExpansion {N : ℕ} {R : Subring ℂ} {K : Type*} [Field K]
    (ρ : R →+* K) (f : Forms N) (hf : ∀ m, coefficient f m ∈ R) : PowerSeries K :=
  PowerSeries.mk (fun m => ρ ⟨coefficient f m, hf m⟩)

/-- All normalized eigenbases at a fixed level have linearly independent reductions away
from a fixed finite set of rational primes. -/
theorem main :
    ∀ N : ℕ, 0 < N → ∃ D : ℤ, D ≠ 0 ∧
      ∀ (p : ℕ) (_ : p.Prime), ¬ (p : ℤ) ∣ D →
      ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ (Forms N)),
        (∀ i, IsNormalizedEigenform (b i)) →
      ∀ (R : Subring ℂ), (∀ x : R, IsAlgebraic ℚ (x : ℂ)) →
      ∀ (hb : ∀ i m, coefficient (b i) m ∈ R)
        (K : Type*) [Field K] [Finite K] [CharP K p] (ρ : R →+* K),
        LinearIndependent K (fun i => reducedExpansion ρ (b i) (hb i)) := by
  sorry

end OMA.S_mo_444881
