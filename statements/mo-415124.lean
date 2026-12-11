import Mathlib

/-!
# Question about infinitude of m-irregular primes

Source: https://mathoverflow.net/questions/415124 (matt stokes)
Credit: @Sylv1an97

We ask whether the two behaviours in the final question can coexist for a
single admissible m. We do not assume the proposed equivalence in the preamble.
-/

namespace OMA.S_mo_415124

-- The fundamental discriminant is -4m. On odd arguments the Kronecker
-- character is the Jacobi symbol, and on even arguments it vanishes.
def chi (m a : ℕ) : ℤ :=
  if Even a then 0 else jacobiSym (-(4 * (m : ℤ))) a

-- Preserve the upper limit n+1 printed in the question, not the usual
-- full-period sum for generalized Bernoulli numbers.
noncomputable def displayed (m n : ℕ) : ℚ :=
  (4 * (m : ℚ)) ^ n * ∑ a ∈ Finset.Icc 1 (n + 1),
    (chi m a : ℚ) * (Polynomial.bernoulli (n + 1)).eval ((a : ℚ) / (4 * m))

-- The Teichmüller character on residues, extended by zero on multiples of p.
noncomputable def omega (p : ℕ) [Fact p.Prime] (a : ℕ) : ℚ_[p] :=
  (WittVector.toPadicInt p (WittVector.teichmuller p (a : ZMod p)) : ℤ_[p])

-- B₁ for χ ωₚ⁻², using the product character modulo 4mp and B₁(t) = t - 1/2.
-- Inversion at zero gives zero, so this also handles nonunits.
noncomputable def twisted (m p : ℕ) [Fact p.Prime] : ℚ_[p] :=
  ∑ a ∈ Finset.Icc 1 (4 * m * p),
    (chi m a : ℚ_[p]) * (omega p a)⁻¹ ^ 2 *
      ((a : ℚ_[p]) / (4 * m * p) - 1 / 2)

def admissible (m p : ℕ) : Prop := p.Prime ∧ 2 < p ∧ Nat.Coprime m p

-- Norm strictly below 1 means membership in p ℤₚ, including the value 0.
def twistPrimes (m : ℕ) : Set ℕ :=
  {p | admissible m p ∧ ∃ hp : Fact p.Prime, ‖@twisted m p hp‖ < 1}

def familyPrimes (m : ℕ) : Set ℕ :=
  {p | admissible m p ∧ ∃ n : ℕ, n ≤ p - 2 ∧ (p : ℤ) ∣ (displayed m n).num}

theorem main : ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ m % 4 ≠ 3 ∧
    (twistPrimes m).Finite ∧ (familyPrimes m).Infinite := by
  sorry

end OMA.S_mo_415124
