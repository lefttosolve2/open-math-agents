import FormalConjectures.ErdosProblems.«647»

-- Reduction Erdos647.erdos_647.variants.lim.R4 of Erdős Problem 647 (divergence variant)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Local Square-Root Window & `⨆`-Elimination Reduction of Erdős Problem 647 (Divergence Variant)

Uses the universal elementary divisor bound `σ 0 m ≤ 2 * Nat.sqrt m` to reduce
`Filter.atTop.Tendsto (fun n ↦ ⨆ m : Fin n, σ 0 m + m - n) Filter.atTop` losslessly to local
divisor spikes inside the square-root window `1 ≤ k < 2 * Nat.sqrt n`:

1. `H1`: **Exact `⨆`-Elimination & Local Square-Root Window Equivalence** — for every `n ≥ 1`
   and `M ≥ 1`, `M ≤ ⨆ m : Fin n, σ 0 m + (m : ℕ) - n` holds if and only if there exists a shift
   `1 ≤ k < n` with `k < 2 * Nat.sqrt n` and `k + M ≤ σ 0 (n - k)`.
2. `H2`: **Pure-`ℕ` Local Window Divisor-Spike Core** — eliminates `⨆`, `Fin n`, truncated
   subtraction, and `Filter.Tendsto`: for every `M ≥ 1`, eventually every `n` has a shift
   `1 ≤ k < min n (2 * Nat.sqrt n)` with `k + M ≤ σ 0 (n - k)`.
-/

namespace OMA.R_Erdos647_erdos_647_variants_lim_R4

open Filter ArithmeticFunction.sigma

/-- Exact `⨆`-elimination and local square-root window equivalence for `n ≥ 1` and `M ≥ 1`. -/
def H1 : Prop :=
  ∀ n M : ℕ, 1 ≤ n → 1 ≤ M →
    ((M ≤ ⨆ m : Fin n, σ 0 m + (m : ℕ) - n) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ k < 2 * Nat.sqrt n ∧ k + M ≤ σ 0 (n - k))

/-- Pure-`ℕ` local square-root window divisor-spike core. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ N : ℕ, ∀ n ≥ N,
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ k < 2 * Nat.sqrt n ∧ k + M ≤ σ 0 (n - k)

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647.variants.lim := by
  intro h1 h2
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_cases hM0 : M = 0
  · subst hM0
    exact ⟨0, fun n _ => Nat.zero_le _⟩
  obtain ⟨N, hN⟩ := h2 M (by omega)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  exact (h1 n M hn1 (by omega)).mpr (hN n hnN)

end OMA.R_Erdos647_erdos_647_variants_lim_R4
