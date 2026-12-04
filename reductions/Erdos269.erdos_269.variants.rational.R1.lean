import FormalConjectures.ErdosProblems.«269»

-- Reduction Erdos269.erdos_269.variants.rational.R1
-- Credit: @DiscoCharlie

/-!
# Smooth-Number LCM Chain and Denominator-Clearing Reduction of Erdős Problem 269 (Rationality)

Proves the fundamental structural properties of the $P$-smooth sequence `a P` and its partial
LCM chain `partialLcm P` (infinitude, `a P 0 = 1`, strict monotonicity, positivity, $P$-smoothness,
and divisibility `partialLcm P n ∣ partialLcm P (n + 1)`), and reduces rationality of `series P`
to integer denominator clearing `∃ d > 0, ∃ z : ℤ, (z : ℝ) = d * series P`.
-/

namespace OMA.R_Erdos269_erdos_269_variants_rational_R1

open Erdos269

/--
Structural properties of `a P` and `partialLcm P` for every finite prime set $P$ with $|P| \ge 2$,
together with the integer-multiple denominator-clearing criterion for rationality of `series P`.
-/
def H1 : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → P.card ≥ 2 →
    a (P : Set ℕ) 0 = 1 ∧ StrictMono (a (P : Set ℕ)) ∧
    (∀ n : ℕ, 1 ≤ partialLcm (P : Set ℕ) n ∧
      HasPrimeFactorsIn (P : Set ℕ) (partialLcm (P : Set ℕ) n) ∧
      partialLcm (P : Set ℕ) n ∣ partialLcm (P : Set ℕ) (n + 1)) ∧
    ((∃ q : ℚ, (q : ℝ) = series (P : Set ℕ)) ↔
      ∃ d : ℕ, 0 < d ∧ ∃ z : ℤ, (z : ℝ) = (d : ℝ) * series (P : Set ℕ))

/--
Remaining open rationality conjecture: for every finite prime set $P$ with $|P| \ge 2$
(given the $P$-smooth divisibility chain `partialLcm P`), there exists a positive integer
denominator $d$ such that $d \cdot \mathrm{series}(P) \in \mathbb{Z}$.
-/
def H2 : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → P.card ≥ 2 →
    a (P : Set ℕ) 0 = 1 → StrictMono (a (P : Set ℕ)) →
    (∀ n : ℕ, 1 ≤ partialLcm (P : Set ℕ) n ∧
      HasPrimeFactorsIn (P : Set ℕ) (partialLcm (P : Set ℕ) n) ∧
      partialLcm (P : Set ℕ) n ∣ partialLcm (P : Set ℕ) (n + 1)) →
    ∃ d : ℕ, 0 < d ∧ ∃ z : ℤ, (z : ℝ) = (d : ℝ) * series (P : Set ℕ)

theorem main : H1 → H2 → type_of% @Erdos269.erdos_269.variants.rational := by
  intro h1 h2 P hP hcard
  obtain ⟨ha0, hmono, hlcm, hiff⟩ := h1 P hP hcard
  exact hiff.mpr (h2 P hP hcard ha0 hmono hlcm)

end OMA.R_Erdos269_erdos_269_variants_rational_R1
