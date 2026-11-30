import Mathlib

/-!
# Maximizing the number of satisfied linear inequalities on a sphere

MathOverflow question 131182 and answer 131215.
https://mathoverflow.net/a/131215

The nonlinear objective is the sum of the piecewise zero-one scores
of the rows of the system. It has the same maximizers as the count
of satisfied inequalities on the unit sphere, and attains its maximum.
-/

namespace OMA.S_mo_131182

open scoped BigOperators

def UnitConstraint {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∑ j, x j ^ 2) = 1

def Satisfies {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (i : Fin m) : Prop :=
  b i ≤ ∑ j, A i j * x j

noncomputable def count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (Satisfies A b x)).card

noncomputable def objective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ i, if (∑ j, A i j * x j) - b i < 0 then 0 else 1

theorem main : ∀ {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ),
    (∃ x, UnitConstraint x ∧
      ∀ y, UnitConstraint y → objective A b y ≤ objective A b x) ∧
    ∀ x, UnitConstraint x →
      ((∀ y, UnitConstraint y → objective A b y ≤ objective A b x) ↔
      (∀ y, UnitConstraint y → count A b y ≤ count A b x)) := by
  sorry

end OMA.S_mo_131182
