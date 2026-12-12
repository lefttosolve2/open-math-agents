import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture

/-!
Reduction of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture` by correlation order `k`:
- `H1`: `k = 1` (shifted Prime Number Theorem for the Liouville function),
- `H2`: `k = 2` (two-point Chowla conjecture with ordered shifts `a < b`),
- `H3`: `3 ≤ k` (higher-order Chowla correlations).
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R2

/-- Order `k = 1`: shifted Cesàro averages of the Liouville function vanish. -/
def H1 : Prop :=
  ∀ s : ℕ, Filter.Tendsto
    (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville (n + s) : ℝ)) / (N : ℝ))
    Filter.atTop (nhds 0)

/-- Order `k = 2`: two-point Chowla correlations with ordered shifts `a < b`. -/
def H2 : Prop :=
  ∀ a b : ℕ, a < b → Filter.Tendsto
    (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.liouville (n + a) : ℝ) *
          (ArithmeticFunction.liouville (n + b) : ℝ)) / (N : ℝ))
    Filter.atTop (nhds 0)

/-- Higher orders `k ≥ 3`: multi-point Chowla correlations. -/
def H3 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (h : Fin k → ℕ), Function.Injective h →
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, (ArithmeticFunction.liouville (n + h i) : ℝ)) /
          (N : ℝ))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 → H3 → type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture := by
  intro h1 h2 h3 k hk h hh
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · simpa [Fin.prod_univ_one] using h1 (h 0)
  · have hne : h 0 ≠ h 1 := fun heq => absurd (hh heq) (by decide)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simpa [Fin.prod_univ_two] using h2 (h 0) (h 1) hlt
    · have hswap :
          (fun N : ℕ ↦
            (∑ n ∈ Finset.Icc 1 N, ∏ i : Fin 2, (ArithmeticFunction.liouville (n + h i) : ℝ)) /
              (N : ℝ)) =
          (fun N : ℕ ↦
            (∑ n ∈ Finset.Icc 1 N,
              (ArithmeticFunction.liouville (n + h 1) : ℝ) *
                (ArithmeticFunction.liouville (n + h 0) : ℝ)) / (N : ℝ)) := by
        ext N
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Fin.prod_univ_two, mul_comm]
      rw [hswap]
      exact h2 (h 1) (h 0) hgt
  · exact h3 k hk3 h hh

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R2
