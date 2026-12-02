import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Bounds.Basic

open scoped BigOperators

namespace OMA.S_mo_88214

/-- A decreasing unit-mass profile, as for the singular values of a unit trace-norm matrix. -/
def IsProfile {n : ℕ} (p : Fin n → ℝ) : Prop :=
  Antitone p ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

/-- A profile with at most the first \(r\) entries nonzero. -/
def IsRankProfile {n : ℕ} (r : ℕ) (p : Fin n → ℝ) : Prop :=
  IsProfile p ∧ ∀ i, r ≤ i.val → p i = 0

noncomputable def halfDistance {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  (∑ i, |p i - q i|) / 2

def retained (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < r

noncomputable def discardedMass {n : ℕ} (r : ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ \ retained n r, p i

/--
For a unit-mass singular-value profile the closest rank-\(r\) unit-mass
profile is at half \(L^1\) distance equal to the discarded tail. The largest
such minimum over input profiles is \((n-r)/n\). This is the finite profile
optimization in the trace-norm approximation problem of MathOverflow 88214.
-/
theorem main :
    ∀ (n r : ℕ), 0 < r → r ≤ n →
    (∀ p : Fin n → ℝ, IsProfile p →
      IsLeast {d : ℝ | ∃ q, IsRankProfile r q ∧ d = halfDistance p q}
        (discardedMass r p)) ∧
    IsGreatest {d : ℝ | ∃ p : Fin n → ℝ, IsProfile p ∧ d = discardedMass r p}
      (((n-r : ℕ) : ℝ) / n) := by
  sorry

end OMA.S_mo_88214
