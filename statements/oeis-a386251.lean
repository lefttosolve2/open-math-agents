import Mathlib

open scoped BigOperators

/-!
# Hohn's shortest diagonal walk conjecture

Source: Charles L. Hohn, OEIS A386251, https://oeis.org/A386251.
Steps have a nonzero entry in every coordinate. Primitivity excludes intermediate
lattice points. Congruence is up to signed coordinate permutation, consistent
with the equal-length companion problem in OEIS A385525. Only nonempty walks
enter the minimization.
-/

namespace OMA.S_oeis_a386251

def normSq {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ i, (v i)^2

def Primitive {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ¬ ∃ d : ℤ, 2 ≤ d ∧ ∀ i, d ∣ v i

def Congruent {n : ℕ} (v w : Fin n → ℤ) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i, |v i| = |w (e i)|

def Diagonal {n : ℕ} (v : Fin n → ℤ) (l : ℕ) : Prop :=
  (∀ i, v i ≠ 0) ∧ Primitive v ∧ normSq v = (l : ℤ)^2

def ClosedWalk {n k : ℕ} (v : Fin k → Fin n → ℤ) (l : Fin k → ℕ) : Prop :=
  (∀ j, Diagonal (v j) (l j)) ∧ (∀ i, ∑ j, v j i = 0) ∧
    (∀ j j', j ≠ j' → ¬ Congruent (v j) (v j'))

def Conjecture : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∃ (v : Fin 3 → Fin n → ℤ) (l : Fin 3 → ℕ),
    ClosedWalk v l ∧
    ∀ (k : ℕ) (w : Fin k → Fin n → ℤ) (d : Fin k → ℕ),
      0 < k → ClosedWalk w d → (∑ j, l j) ≤ ∑ j, d j

theorem main : Conjecture := by
  sorry

end OMA.S_oeis_a386251
