import FormalConjectures.ErdosProblems.«18»

-- Reduction Erdos18.erdos_18a.R3 of Erdős Problem 18a
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-`ℕ` Iterated-Log Divisor-Subset-Sum Reduction of Erdős Problem 18a

Reduces Erdős Problem 18a (`∃ C > 0, ∃ᶠ m, Nat.IsPractical m ∧ practicalH m < (log (log m)) ^ C`)
into two exact, lossless steps:

1. `H1`: **Practicality & `practicalH`-Budget Bridge** — for every `m ≥ 1` and `K : ℕ`, if every
   `r ∈ Finset.Icc 1 m` is the sum of at most `K` distinct divisors of `m`, then `Nat.IsPractical m`
   and `Erdos18.practicalH m ≤ K`.
2. `H2`: **Pure-`ℕ` Iterated-Log Practicality Core** — eliminates `Nat.IsPractical`, `practicalH`,
   `subsetSums`, `sInf`, `Real.log`, `Real.rpow`, and `Filter.Frequently` completely: there exists
   `d ≥ 1` such that for arbitrarily large `m ≥ 16`, every `r ∈ [1, m]` is a sum of at most
   `(Nat.log 2 (Nat.log 2 m + 1)) ^ d` distinct divisors of `m`.

`main` converts `H2` to `∃ᶠ m in atTop`, applies `H1`, and proves the asymptotic iterated-log
comparison `(Nat.log 2 (Nat.log 2 m + 1)) ^ d < (Real.log (Real.log m)) ^ (d + 1)`.
-/

namespace OMA.R_Erdos18_erdos_18a_R3

open Filter Finset Real

/-- Practicality and `practicalH` upper-bound bridge from uniform bounded-cardinality
divisor-subset sums over `Finset.Icc 1 m`. -/
def H1 : Prop :=
  ∀ m K : ℕ, 1 ≤ m →
    (∀ r ∈ Finset.Icc 1 m, ∃ S : Finset ℕ, S ⊆ m.divisors ∧ S.card ≤ K ∧ ∑ d ∈ S, d = r) →
    Nat.IsPractical m ∧ Erdos18.practicalH m ≤ K

/-- Pure-`ℕ` iterated-log practical divisor-sum core: there exists `d ≥ 1` such that for
arbitrarily large `m ≥ 16`, every `r ∈ [1, m]` is a sum of at most
`(Nat.log 2 (Nat.log 2 m + 1)) ^ d` distinct divisors of `m`. -/
def H2 : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∀ M : ℕ, ∃ m ≥ M, 16 ≤ m ∧
    ∀ r ∈ Finset.Icc 1 m, ∃ S : Finset ℕ,
      S ⊆ m.divisors ∧ S.card ≤ (Nat.log 2 (Nat.log 2 m + 1)) ^ d ∧ ∑ d' ∈ S, d' = r

theorem main : H1 → H2 → type_of% @Erdos18.erdos_18a := by
  rintro h1 ⟨d, hd1, h2⟩
  refine ⟨((d + 1 : ℕ) : ℝ), by exact_mod_cast (by omega : 0 < d + 1), ?_⟩
  rw [Filter.frequently_atTop]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_tend : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_tend : Tendsto (fun m : ℕ => Real.log (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  let B : ℝ := max (max 2 (Real.log (2 / Real.log 2))) ((2 / Real.log 2) ^ d + 1)
  have hev1 : ∀ᶠ m : ℕ in atTop, 2 / Real.log 2 ≤ Real.log (m : ℝ) :=
    hlog_tend.eventually_ge_atTop _
  have hev2 : ∀ᶠ m : ℕ in atTop, B ≤ Real.log (Real.log (m : ℝ)) :=
    hloglog_tend.eventually_ge_atTop B
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  intro N
  obtain ⟨m, hm_ge, hm16, hrep⟩ := h2 (max N M0)
  have hmN : N ≤ m := (le_max_left _ _).trans hm_ge
  have hmM0 : M0 ≤ m := (le_max_right _ _).trans hm_ge
  obtain ⟨hlogm, hloglogm⟩ := hM0 m hmM0
  have ⟨hprac, hHle⟩ := h1 m ((Nat.log 2 (Nat.log 2 m + 1)) ^ d) (by omega) hrep
  refine ⟨m, hmN, hprac, ?_⟩
  have hlog_nat1 : (Nat.log 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0))
  have h1_le_logm : (1 : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hlog2_le : Real.log (2 : ℝ) ≤ 2 / Real.log 2 := by
      have : Real.log (2 : ℝ) < 1 := by
        have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
        linarith
      rw [le_div_iff₀ hlog2_pos]
      nlinarith
    linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := by
    have : 0 < 2 / Real.log 2 := by positivity
    linarith
  have hinner : ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log (m : ℝ) := by
    push_cast
    calc (Nat.log 2 m : ℝ) + 1
        ≤ Real.log (m : ℝ) / Real.log 2 + Real.log (m : ℝ) / Real.log 2 :=
          add_le_add hlog_nat1 h1_le_logm
      _ = (2 / Real.log 2) * Real.log (m : ℝ) := by ring
  have hlog_inner : Real.log ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ 2 * Real.log (Real.log (m : ℝ)) := by
    have hpos_in : (0 : ℝ) < ((Nat.log 2 m + 1 : ℕ) : ℝ) := by positivity
    have h1' : Real.log ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤
        Real.log ((2 / Real.log 2) * Real.log (m : ℝ)) :=
      Real.log_le_log hpos_in hinner
    rw [Real.log_mul (by positivity) hlogm_pos.ne'] at h1'
    have hconst : Real.log (2 / Real.log 2) ≤ Real.log (Real.log (m : ℝ)) :=
      ((le_max_right 2 _).trans (le_max_left _ _)).trans hloglogm
    linarith
  have hlog_nat2 : (Nat.log 2 (Nat.log 2 m + 1) : ℝ) ≤
      (2 / Real.log 2) * Real.log (Real.log (m : ℝ)) := by
    have hstep : (Nat.log 2 (Nat.log 2 m + 1) : ℝ) * Real.log 2 ≤
        Real.log ((Nat.log 2 m + 1 : ℕ) : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : Nat.log 2 m + 1 ≠ 0))
    have hdiv := (le_div_iff₀ hlog2_pos).mpr hstep
    calc (Nat.log 2 (Nat.log 2 m + 1) : ℝ)
        ≤ Real.log ((Nat.log 2 m + 1 : ℕ) : ℝ) / Real.log 2 := hdiv
      _ ≤ (2 * Real.log (Real.log (m : ℝ))) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog_inner hlog2_pos.le
      _ = (2 / Real.log 2) * Real.log (Real.log (m : ℝ)) := by ring
  have hll_ge2 : (2 : ℝ) ≤ Real.log (Real.log (m : ℝ)) :=
    ((le_max_left 2 _).trans (le_max_left _ _)).trans hloglogm
  have hll_gt : (2 / Real.log 2) ^ d < Real.log (Real.log (m : ℝ)) := by
    have hB : (2 / Real.log 2) ^ d + 1 ≤ Real.log (Real.log (m : ℝ)) :=
      (le_max_right _ _).trans hloglogm
    linarith
  have hH_cast : (Erdos18.practicalH m : ℝ) ≤ ((Nat.log 2 (Nat.log 2 m + 1)) : ℝ) ^ d := by
    exact_mod_cast hHle
  rw [Real.rpow_natCast]
  calc (Erdos18.practicalH m : ℝ)
      ≤ ((Nat.log 2 (Nat.log 2 m + 1)) : ℝ) ^ d := hH_cast
    _ ≤ ((2 / Real.log 2) * Real.log (Real.log (m : ℝ))) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_nat2 d
    _ = (2 / Real.log 2) ^ d * (Real.log (Real.log (m : ℝ))) ^ d := mul_pow _ _ _
    _ < Real.log (Real.log (m : ℝ)) * (Real.log (Real.log (m : ℝ))) ^ d :=
        mul_lt_mul_of_pos_right hll_gt (pow_pos (by linarith) d)
    _ = (Real.log (Real.log (m : ℝ))) ^ (d + 1) := by rw [pow_succ']

end OMA.R_Erdos18_erdos_18a_R3
