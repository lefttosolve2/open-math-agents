import FormalConjectures.ErdosProblems.«18»

-- Reduction Erdos18.erdos_18b.R3 of Erdős Problem 18b
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-`ℕ` Factorial Divisor-Budget & Step-Bound Reduction of Erdős Problem 18b

Reduces Erdős Problem 18b (`∀ ε > 0, ∀ᶠ n, (practicalH n.factorial : ℝ) < n ^ ε`) to a pure-`ℕ`
bounded-cardinality divisor-subset-sum problem, pairing it with the classical step inequality
`practicalH (n + 1).factorial ≤ practicalH n.factorial + 1`:

1. `H1`: **Factorial `practicalH`-Budget Bridge & Step Inequality** — proves both that uniform
   `≤ K` divisor-subset sums over `[1, n!]` imply `practicalH n.factorial ≤ K`, and that
   `practicalH (n + 1).factorial ≤ practicalH n.factorial + 1` for all `n ≥ 1`.
2. `H2`: **Pure-`ℕ` Power-Saving Factorial Divisor-Sum Core** — eliminates `practicalH`,
   `subsetSums`, `sInf`, `Real.rpow`, and `ℝ` completely: for every `k ≥ 1`, eventually there
   exists `K` with `K ^ k < n` such that every `r ∈ [1, n!]` is a sum of at most `K` distinct
   divisors of `n!`.
-/

namespace OMA.R_Erdos18_erdos_18b_R3

open Filter Finset Real

/-- Factorial `practicalH`-budget bridge and Erdős's recursive step inequality
`practicalH (n + 1).factorial ≤ practicalH n.factorial + 1`. -/
def H1 : Prop :=
  (∀ n K : ℕ,
    (∀ r ∈ Finset.Icc 1 n.factorial,
      ∃ S : Finset ℕ, S ⊆ n.factorial.divisors ∧ S.card ≤ K ∧ ∑ d ∈ S, d = r) →
    Erdos18.practicalH n.factorial ≤ K) ∧
  (∀ n : ℕ, 1 ≤ n → Erdos18.practicalH (n + 1).factorial ≤ Erdos18.practicalH n.factorial + 1)

/-- Pure-`ℕ` power-saving factorial divisor-sum core: for every `k ≥ 1`, eventually there exists
`K` with `K ^ k < n` such that every `r ∈ [1, n!]` is a sum of at most `K` distinct divisors
of `n!`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ, K ^ k < n ∧
    ∀ r ∈ Finset.Icc 1 n.factorial,
      ∃ S : Finset ℕ, S ⊆ n.factorial.divisors ∧ S.card ≤ K ∧ ∑ d ∈ S, d = r

theorem main : H1 → H2 → type_of% @Erdos18.erdos_18b := by
  rintro ⟨hbud, _⟩ h2 ε hε
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have : (0 : ℝ) < 1 / ε := div_pos one_pos hε
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have h1' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
    linarith [mul_comm (k : ℝ) ε]
  obtain ⟨N, hN⟩ := h2 k hk1
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨K, hKpow, hrep⟩ := hN n hnN
  have hHle : Erdos18.practicalH n.factorial ≤ K := hbud n K hrep
  have hKlt : (K : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hpow : (K : ℝ) ^ k < ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) k, ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hexp : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel hk_pos.ne'
      rw [hexp, Real.rpow_one]
      exact_mod_cast hKpow
    exact lt_of_pow_lt_pow_left₀ k (Real.rpow_nonneg (Nat.cast_nonneg n) _) hpow
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hnR1 hinv_le
  exact lt_of_le_of_lt (by exact_mod_cast hHle) (lt_of_lt_of_le hKlt hrpow_le)

end OMA.R_Erdos18_erdos_18b_R3
