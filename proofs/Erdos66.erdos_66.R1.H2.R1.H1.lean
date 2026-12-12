import OMAReductions.R_Erdos66_erdos_66_R1_H2_R1

-- Step Erdos66.erdos_66.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `Erdos66.erdos_66.R1.H2.R1.H1`

Proves the three analytic and combinatorial components of the asymptotic-tail reduction for
`Erdos66.erdos_66.R1.H2`:
1. **Weight bound (`weight_bounds`)**: for `j : ℕ`, `1 ≤ (j : ℝ) + 1`, so
   `Real.log ((j : ℝ) + 1) ≤ (j : ℝ)` via `Real.log_le_sub_one_of_pos`, giving
   `(1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ≤ 1` and hence `0 ≤ p j ≤ a`.
2. **Antidiagonal convolution envelope (`conv_envelope`)**: since `0 ≤ p j ≤ a`, every centered
   error satisfies `|d j| ≤ max 1 a`, so summing over `Finset.Nat.antidiagonal n` (of cardinality
   `n + 1`) yields `|sumConv d d n| ≤ (n + 1) * (max 1 a) ^ 2` and therefore
   `|sumConv d d n / Real.log n| ≤ (n + 1) * (max 1 a) ^ 2 / |Real.log n|`.
3. **Small-horizon prefix-discrepancy discharge (`prefix_rounding_discharge`)**: applies
   `OMA.R_Erdos66_erdos_66_R1.round_prefix` directly using `0 ≤ p j ≤ a ≤ 1`.
-/

namespace OMA.Erdos66TailRoundingH1

open AdditiveCombinatorics Finset

private lemma weight_bounds (a : ℝ) (ha : 0 < a) (i : ℕ) :
    0 ≤ a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1)) ∧
    a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1)) ≤ a := by
  have hx_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hlog_le : Real.log ((i : ℝ) + 1) ≤ (i : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hx_pos
    linarith
  have hfrac_le : (1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hx_pos]
    linarith
  have hsqrt_le : Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1)) ≤ 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hfrac_le
  refine ⟨mul_nonneg ha.le (Real.sqrt_nonneg _), ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hsqrt_le ha.le
  linarith

private lemma conv_envelope (a : ℝ) (ha : 0 < a) (S : Finset ℕ) (n : ℕ) :
    let p : ℕ → ℝ := fun j ↦ a * Real.sqrt ((1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1))
    let d : ℕ → ℝ := fun j ↦ (if j ∈ S then 1 else 0) - p j
    |sumConv d d n / Real.log n| ≤ ((n + 1 : ℕ) : ℝ) * (max 1 a) ^ 2 / |Real.log n| := by
  intro p d
  have hd_bd : ∀ j : ℕ, |d j| ≤ max 1 a := by
    intro j
    obtain ⟨hp0, hpa⟩ := weight_bounds a ha j
    have h1m : (1 : ℝ) ≤ max 1 a := le_max_left 1 a
    have ham : a ≤ max 1 a := le_max_right 1 a
    dsimp only [d, p]
    rw [abs_le]
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      constructor <;> linarith
    · rw [if_neg hj]
      constructor <;> linarith
  have hconv : |sumConv d d n| ≤ ((n + 1 : ℕ) : ℝ) * (max 1 a) ^ 2 := by
    rw [sumConv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc |∑ k ∈ range (n + 1), d k * d (n - k)|
        ≤ ∑ k ∈ range (n + 1), |d k * d (n - k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range (n + 1), (max 1 a) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, sq]
        exact mul_le_mul (hd_bd k) (hd_bd (n - k)) (abs_nonneg _)
          (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 a))
      _ = ((range (n + 1)).card : ℝ) * (max 1 a) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n + 1 : ℕ) : ℝ) * (max 1 a) ^ 2 := by
        rw [Finset.card_range]
  rw [abs_div]
  exact div_le_div_of_nonneg_right hconv (abs_nonneg _)

private lemma prefix_rounding_discharge (a D : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hD1 : 1 ≤ D)
    (N : ℕ) :
    let p : ℕ → ℝ := fun j ↦ a * Real.sqrt ((1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1))
    ∃ S : Finset ℕ, S ⊆ range (N + 1) ∧
      ∀ n ≤ N, |∑ i ∈ range (n + 1), ((if i ∈ S then (1 : ℝ) else 0) - p i)| ≤ D := by
  intro p
  have hp0 : ∀ i : ℕ, 0 ≤ p i := fun i => (weight_bounds a ha0 i).1
  have hp1 : ∀ i : ℕ, p i ≤ 1 := fun i => (weight_bounds a ha0 i).2.trans ha1
  obtain ⟨S, hSsub, hSdisc⟩ := OMA.R_Erdos66_erdos_66_R1.round_prefix p hp0 hp1 N
  exact ⟨S, hSsub, fun n hn => (hSdisc n hn).trans hD1⟩

end OMA.Erdos66TailRoundingH1

open OMA.Erdos66TailRoundingH1 in
theorem OMA.solution : OMA.R_Erdos66_erdos_66_R1_H2_R1.H1 :=
  ⟨weight_bounds, conv_envelope, prefix_rounding_discharge⟩
