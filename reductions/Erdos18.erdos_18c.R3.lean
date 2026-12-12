import FormalConjectures.ErdosProblems.«18»

-- Reduction Erdos18.erdos_18c.R3 of Erdős Problem 18c
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Multiplicative Subadditivity & Pure-`ℕ` Polylog Reduction of Erdős Problem 18c

Reduces Erdős Problem 18c (`∃ C > 0, ∀ᶠ n, (practicalH n.factorial : ℝ) < (Real.log n) ^ C`)
into two exact steps, pairing the subset-sum bridge with the classical **multiplicative
subadditivity inequality** for practical numbers (`practicalH (a * b) ≤ practicalH a + practicalH b`):

1. `H1`: **Multiplicative Subadditivity & Factorial Budget Bridge** — proves both
   `Nat.IsPractical a → Nat.IsPractical b → 1 ≤ a → 1 ≤ b → practicalH (a * b) ≤ practicalH a + practicalH b`
   and that uniform `≤ K` divisor-subset sums over `[1, n!]` imply `practicalH n.factorial ≤ K`.
2. `H2`: **Pure-`ℕ` Polylogarithmic Factorial Divisor-Sum Core** — eliminates `practicalH`,
   `subsetSums`, `sInf`, `Real.log`, and `Real.rpow`: there exist `d ≥ 1` and `N` such that for
   all `n ≥ N`, every `r ∈ [1, n!]` is a sum of at most `(Nat.log 2 (n + 2)) ^ d` distinct
   divisors of `n!`.
-/

namespace OMA.R_Erdos18_erdos_18c_R3

open Filter Finset Real

/-- Multiplicative subadditivity of `Erdos18.practicalH` for positive practical numbers, together
with the bounded-cardinality divisor-subset-sum bridge for `n.factorial`. -/
def H1 : Prop :=
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.IsPractical a → Nat.IsPractical b →
    Erdos18.practicalH (a * b) ≤ Erdos18.practicalH a + Erdos18.practicalH b) ∧
  (∀ n K : ℕ,
    (∀ r ∈ Finset.Icc 1 n.factorial,
      ∃ S : Finset ℕ, S ⊆ n.factorial.divisors ∧ S.card ≤ K ∧ ∑ d ∈ S, d = r) →
    Erdos18.practicalH n.factorial ≤ K)

/-- Pure-`ℕ` polylogarithmic factorial divisor-sum core: there exist `d ≥ 1` and `N` such that for
all `n ≥ N`, every `r ∈ [1, n!]` is a sum of at most `(Nat.log 2 (n + 2)) ^ d` distinct divisors
of `n!`. -/
def H2 : Prop :=
  ∃ d N : ℕ, 1 ≤ d ∧ ∀ n ≥ N,
    ∀ r ∈ Finset.Icc 1 n.factorial,
      ∃ S : Finset ℕ, S ⊆ n.factorial.divisors ∧ S.card ≤ (Nat.log 2 (n + 2)) ^ d ∧ ∑ x ∈ S, x = r

theorem main : H1 → H2 → type_of% @Erdos18.erdos_18c := by
  rintro ⟨_, hbud⟩ ⟨d, N, hd1, h2⟩
  refine ⟨((d + 1 : ℕ) : ℝ), by exact_mod_cast (by omega : 0 < d + 1), ?_⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, max 2 ((2 / Real.log 2) ^ d + 1) ≤ Real.log (n : ℝ) :=
    hlog_tend.eventually_ge_atTop _
  filter_upwards [hev, eventually_ge_atTop (max N 4)] with n hlogn hnge
  have hnN : N ≤ n := (le_max_left _ _).trans hnge
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hnge
  have hHle : Erdos18.practicalH n.factorial ≤ (Nat.log 2 (n + 2)) ^ d :=
    hbud n ((Nat.log 2 (n + 2)) ^ d) (h2 n hnN)
  have hnatlog_le : (Nat.log 2 (n + 2) : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
    have hstep : (Nat.log 2 (n + 2) : ℝ) * Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0))
    have hdiv := (le_div_iff₀ hlog2_pos).mpr hstep
    have hle_sq : ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n + 2 ≤ n ^ 2 := by nlinarith
      exact_mod_cast this
    have hlog_sq : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log ((n + 2 : ℕ) : ℝ)
          ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle_sq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
    calc (Nat.log 2 (n + 2) : ℝ)
        ≤ Real.log ((n + 2 : ℕ) : ℝ) / Real.log 2 := hdiv
      _ ≤ (2 * Real.log (n : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog_sq hlog2_pos.le
      _ = (2 / Real.log 2) * Real.log (n : ℝ) := by ring
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlogn
  have hlogn_gt : (2 / Real.log 2) ^ d < Real.log (n : ℝ) := by
    have h := (le_max_right (2 : ℝ) _).trans hlogn
    linarith
  have hH_cast : (Erdos18.practicalH n.factorial : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) ^ d := by
    exact_mod_cast hHle
  rw [Real.rpow_natCast]
  calc (Erdos18.practicalH n.factorial : ℝ)
      ≤ (Nat.log 2 (n + 2) : ℝ) ^ d := hH_cast
    _ ≤ ((2 / Real.log 2) * Real.log (n : ℝ)) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog_le d
    _ = (2 / Real.log 2) ^ d * (Real.log (n : ℝ)) ^ d := mul_pow _ _ _
    _ < Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ d :=
        mul_lt_mul_of_pos_right hlogn_gt (pow_pos (by linarith) d)
    _ = (Real.log (n : ℝ)) ^ (d + 1) := by rw [pow_succ']

end OMA.R_Erdos18_erdos_18c_R3
