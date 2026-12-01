import Mathlib

/-!
# Showing the positivity of p-adic density of zeroes of a polynomial

Source: https://mathoverflow.net/questions/227342
Credit: @jaredwilder

READING CHOICES:
- The ambient dimension is n, with variables indexed by Fin n.
- The prime p is supplied by Fact p.Prime; nonsingular means at least one partial derivative at the p-adic unit root is nonzero, not necessarily a unit.
- Solutions at level t are vectors of units in ZMod (p^t) on which the integer polynomial vanishes.
- The density is the real limit of the normalized solution counts, as defined in the question. Positivity is asserted whenever that limit exists; no claim of finite convergence in the presence of other singular roots is made.
-/

open scoped BigOperators
open Filter Topology

namespace OMA.S_mo_227342

noncomputable def solCount (p n t : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin n) ℤ) : ℕ := by
  classical
  let : NeZero (p^t) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact Fintype.card {x : Fin n → (ZMod (p^t))ˣ //
    f.eval₂ (Int.castRingHom _) (fun j => (x j : ZMod (p^t))) = 0}

noncomputable def density (p n t : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin n) ℤ) : ℝ :=
  (p:ℝ)^t * solCount p n t f / (Nat.totient (p^t) : ℝ)^n

/-- The limit, when it exists, is positive in the presence of a nonsingular unit root. -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin n) ℤ)
    (a : Fin n → ℤ_[p]ˣ),
    f.eval₂ (Int.castRingHom _) (fun j => (a j : ℤ_[p])) = 0 →
    (∃ i, (f.pderiv i).eval₂ (Int.castRingHom _) (fun j => (a j : ℤ_[p])) ≠ 0) →
    ∀ μ : ℝ, Tendsto (fun t => density p n t f) atTop (𝓝 μ) → 0 < μ := by
  sorry

end OMA.S_mo_227342
