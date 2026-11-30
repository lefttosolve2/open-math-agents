import Mathlib

/-!
# Sharp interval criterion for small maximal minors of an augmented matrix

Source: https://mathoverflow.net/questions/256366

The maximal minors of [A | b] are det A and, up to signs, Cramer's determinants.
Exactly one entry of b varies over the integer interval [lo, hi]. For an integer
bound B ≥ 1, feasibility in some dimension is equivalent to hi − lo ≤ 2B.
Dimension one works exactly when both endpoints have absolute value at most B.
In every other feasible case dimension two suffices, with det A = 1.
Taking B = floor √p and the integer endpoints of (βp,p) answers the design question.
-/

namespace OMA.S_mo_256366

open Matrix

def Works {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (j : Fin n)
    (lo hi B : ℤ) : Prop :=
  A.det ≠ 0 ∧ |A.det| ≤ B ∧
    ∀ a ∈ Set.Icc lo hi, ∀ i, |(cramer A (Function.update b j a)) i| ≤ B

def Feasible (n : ℕ) (lo hi B : ℤ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (j : Fin n), Works A b j lo hi B

theorem main :
    ∀ lo hi B : ℤ, lo ≤ hi → 1 ≤ B →
      ((∃ n, Feasible n lo hi B) ↔ hi - lo ≤ 2 * B) ∧
      (Feasible 1 lo hi B ↔ |lo| ≤ B ∧ |hi| ≤ B) ∧
      (hi - lo ≤ 2 * B → ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (b : Fin 2 → ℤ) (j : Fin 2),
        A.det = 1 ∧ Works A b j lo hi B) := by
  sorry

end OMA.S_mo_256366
