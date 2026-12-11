import FormalConjectures.ErdosProblems.«604»

-- Reduction Erdos604.erdos_604.variants.sqrt_log.R4 of Erdős Problem 604 (pinned distances √log)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Optimal-Configuration & Pure-`ℕ` Squared-Log Reduction of Erdős Problem 604 (`n / √(log n)`)

Reduces the sharp pinned distinct distance conjecture
`(fun n => (n : ℝ) / (n : ℝ).log.sqrt) =O[atTop] (fun n => (pinnedDistinctDistances n : ℝ))`
into two exact, lossless steps:

1. `H1`: **Optimal `n`-Point Configuration Existence Bridge** — for every `n : ℕ`, the set
   defining `Erdos604.pinnedDistinctDistances n` is nonempty, so there exists an `n`-point
   configuration `A : Finset ℝ²` realizing the infimum: every `x ∈ A` has
   `distinctDistancesFrom A x ≤ Erdos604.pinnedDistinctDistances n`.
2. `H2`: **Pure-`ℕ` Squared-Log Pinned-Distance Core** — eliminates `pinnedDistinctDistances`,
   `sInf`, `Real.log`, `Real.sqrt`, and `=O[atTop]`: there exist `C ≥ 1` and `N0` such that
   every `n`-point set `A : Finset ℝ²` (`n ≥ N0`) contains a point `x ∈ A` with
   `n ^ 2 ≤ C * (Nat.log 2 n + 1) * (distinctDistancesFrom A x) ^ 2`.
-/

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R4

open Filter Real
open scoped EuclideanGeometry Finset

/-- Optimal `n`-point configuration bridge: for every `n : ℕ`, there exists an `n`-point set
`A : Finset ℝ²` in which every point has at most `Erdos604.pinnedDistinctDistances n` distinct
distances to the rest of `A`. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ A : Finset ℝ², #A = n ∧
    ∀ x ∈ A, distinctDistancesFrom A x ≤ Erdos604.pinnedDistinctDistances n

/-- Pure-`ℕ` squared-log pinned-distance core: there exist `C ≥ 1` and `N0` such that every
`n`-point set `A : Finset ℝ²` (`n ≥ N0`) has a point `x ∈ A` satisfying
`n ^ 2 ≤ C * (Nat.log 2 n + 1) * (distinctDistancesFrom A x) ^ 2`. -/
def H2 : Prop :=
  ∃ C N0 : ℕ, 1 ≤ C ∧ ∀ n ≥ N0, ∀ A : Finset ℝ², #A = n →
    ∃ x ∈ A, n ^ 2 ≤ C * (Nat.log 2 n + 1) * (distinctDistancesFrom A x) ^ 2

theorem main : H1 → H2 → type_of% @Erdos604.erdos_604.variants.sqrt_log := by
  rintro h1 ⟨C, N0, hC1, h2⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let M : ℝ := 2 / Real.log 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let Kconst : ℝ := Real.sqrt ((C : ℝ) * M)
  have hlog_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ev : ∀ᶠ n : ℕ in atTop, max 1 (Real.log 2) ≤ Real.log (n : ℝ) :=
    hlog_tend.eventually_ge_atTop _
  rw [Asymptotics.isBigO_iff]
  refine ⟨Kconst, ?_⟩
  filter_upwards [hlog_ev, eventually_ge_atTop (max N0 2)] with n hnlog hnge
  have hnN0 : N0 ≤ n := (le_max_left _ _).trans hnge
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hnge
  obtain ⟨A, hAcard, hAopt⟩ := h1 n
  obtain ⟨x, hxA, hxbd⟩ := h2 n hnN0 A hAcard
  have hxle : distinctDistancesFrom A x ≤ Erdos604.pinnedDistinctDistances n := hAopt x hxA
  have hnat : n ^ 2 ≤ C * (Nat.log 2 n + 1) * (Erdos604.pinnedDistinctDistances n) ^ 2 := by
    calc n ^ 2 ≤ C * (Nat.log 2 n + 1) * (distinctDistancesFrom A x) ^ 2 := hxbd
      _ ≤ C * (Nat.log 2 n + 1) * (Erdos604.pinnedDistinctDistances n) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxle 2)
  have hnatlog_le : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ M * Real.log (n : ℝ) := by
    have h1' : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    have h2' : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (by simpa using (le_max_right 1 (Real.log 2)).trans hnlog)
    push_cast
    dsimp [M]
    calc (Nat.log 2 n : ℝ) + 1
        ≤ Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) / Real.log 2 := add_le_add h1' h2'
      _ = 2 / Real.log 2 * Real.log (n : ℝ) := by ring
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hnlog)
  have hsq_R : (n : ℝ) ^ 2 ≤
      (Kconst * Real.sqrt (Real.log (n : ℝ)) * (Erdos604.pinnedDistinctDistances n : ℝ)) ^ 2 := by
    have hcast : (n : ℝ) ^ 2 ≤
        (C : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Erdos604.pinnedDistinctDistances n : ℝ) ^ 2 := by
      exact_mod_cast hnat
    calc (n : ℝ) ^ 2
        ≤ (C : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Erdos604.pinnedDistinctDistances n : ℝ) ^ 2 := hcast
      _ ≤ (C : ℝ) * (M * Real.log (n : ℝ)) * (Erdos604.pinnedDistinctDistances n : ℝ) ^ 2 := by
          gcongr
      _ = (Kconst * Real.sqrt (Real.log (n : ℝ)) * (Erdos604.pinnedDistinctDistances n : ℝ)) ^ 2 := by
          dsimp [Kconst]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlogn_pos.le]
          ring
  have hn_le : (n : ℝ) ≤
      Kconst * Real.sqrt (Real.log (n : ℝ)) * (Erdos604.pinnedDistinctDistances n : ℝ) := by
    have hrhs_nonneg : 0 ≤ Kconst * Real.sqrt (Real.log (n : ℝ)) * (Erdos604.pinnedDistinctDistances n : ℝ) := by
      dsimp [Kconst]; positivity
    calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
      _ ≤ Real.sqrt ((Kconst * Real.sqrt (Real.log (n : ℝ)) *
            (Erdos604.pinnedDistinctDistances n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_R
      _ = Kconst * Real.sqrt (Real.log (n : ℝ)) * (Erdos604.pinnedDistinctDistances n : ℝ) :=
          Real.sqrt_sq hrhs_nonneg
  have hsqlog_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogn_pos
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)),
      Real.norm_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ hsqlog_pos]
  linarith

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R4
