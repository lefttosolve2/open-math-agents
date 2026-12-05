import FormalConjectures.ErdosProblems.«661»
import Mathlib

/-!
# Disjoint-free oversized squared-distance palette reduction for Erdős Problem 661

Eliminates `EuclideanSpace`, `Disjoint`, exact cardinalities `#A = #B = n`, and `Real.sqrt`
from `Erdos661.erdos_661`:

* `H1`: Any two finite subsets `A, B ⊆ ℝ × ℝ` (not required to be disjoint) with `n ≤ A.card`
  and `2 * n ≤ B.card` yield `minimalCrossDistances ℝ² n ≤ |{(x₁ - x₂)² + (y₁ - y₂)²}|`.
* `H2`: Open core: for every `ε > 0`, eventually there exist `A, B : Finset (ℝ × ℝ)` with
  `n ≤ A.card`, `2 * n ≤ B.card`, and at most `ε * (n / √(log n))` distinct squared cross
  distances.
-/

namespace OMA.R_Erdos661_erdos_661_R4

open Filter Finset Asymptotics EuclideanGeometry
open scoped Classical

/-- Extraction and squared-distance embedding bridge: oversized possibly overlapping planar sets
`A, B ⊆ ℝ × ℝ` bound `minimalCrossDistances ℝ² n` by their squared cross-distance count. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A B : Finset (ℝ × ℝ)), n ≤ A.card → 2 * n ≤ B.card →
    Erdos661.minimalCrossDistances ℝ² n ≤
      ((A ×ˢ B).image fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (p.1.1 - p.2.1) ^ 2 + (p.1.2 - p.2.2) ^ 2).card

/-- Open core: oversized planar pairs with `o(n / √(log n))` squared cross distances. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ A B : Finset (ℝ × ℝ), n ≤ A.card ∧ 2 * n ≤ B.card ∧
      ((((A ×ˢ B).image fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (p.1.1 - p.2.1) ^ 2 + (p.1.2 - p.2.2) ^ 2).card : ℕ) : ℝ) ≤
        ε * ((n : ℝ) / (Real.log (n : ℝ)).sqrt)

theorem main : H1 → H2 → type_of% @Erdos661.erdos_661 := by
  intro h1 h2
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h2 ε hε, Filter.eventually_ge_atTop 2] with n ⟨A, B, hA, hB, hcard⟩ hn2
  have hle_nat : Erdos661.minimalCrossDistances ℝ² n ≤
      ((A ×ˢ B).image fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (p.1.1 - p.2.1) ^ 2 + (p.1.2 - p.2.2) ^ 2).card := h1 n A B hA hB
  have hle_real : (Erdos661.minimalCrossDistances ℝ² n : ℝ) ≤
      ε * ((n : ℝ) / (Real.log (n : ℝ)).sqrt) :=
    le_trans (by exact_mod_cast hle_nat) hcard
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrhs_nn : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)).sqrt :=
    div_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact hle_real

end OMA.R_Erdos661_erdos_661_R4
