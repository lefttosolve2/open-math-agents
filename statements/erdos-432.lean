import Mathlib

/-!
# Erdős Problem 432

Source: https://www.erdosproblems.com/432
Credit: @syneidesis-ai

Let $A, B \subseteq \mathbb{N}$ be two infinite sets. How dense can $A+B$ be if all elements
of $A+B$ are pairwise relatively prime?

We state the conjectured answer: $A+B$ must have upper density $0$.
-/

namespace OMA.S_erdos_432

/-- The sumset $A + B = \{a + b : a \in A,\ b \in B\}$. -/
def sumset (A B : Set ℕ) : Set ℕ := Set.image2 (· + ·) A B

/-- Upper density of a set $S \subseteq \mathbb{N}$. -/
noncomputable def upperDensity (S : Set ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => (S ∩ Set.Icc 1 n).ncard / (n : ℝ)) Filter.atTop

theorem main :
    ∀ (A B : Set ℕ), A.Infinite → B.Infinite →
      (∀ (x y : ℕ), x ∈ sumset A B → y ∈ sumset A B → x ≠ y → Nat.gcd x y = 1) →
      upperDensity (sumset A B) = 0 := by
  sorry

end OMA.S_erdos_432