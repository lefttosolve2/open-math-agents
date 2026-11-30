import OMAStatements.S_mo_251276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251276.main := by
  constructor
  · have hζ := hasSum_zeta_two
    have hζ' := (hasSum_nat_add_iff' (k := 1)).mpr hζ
    simpa using hζ'
  · have hterm (k : ℕ) :
        (1 : ℝ) / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1)) =
          (1 / ((k : ℝ) + 1)) - (1 / ((k : ℝ) + 2)) := by
      have h₁ : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h₂ : ((k : ℝ) + 2) ≠ 0 := by positivity
      have h₃ : (((k : ℝ) + 1)^2 + ((k : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
      ring
    have hnonneg (k : ℕ) :
        0 ≤ (1 : ℝ) / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1)) := by
      positivity
    apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg 1).2
    have hsum (n : ℕ) :
        (∑ k ∈ Finset.range n, (1 : ℝ) /
          (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1))) =
          1 - 1 / ((n : ℝ) + 1) := by
      simp_rw [hterm]
      simpa only [Nat.cast_zero, zero_add, one_div, inv_one,
        Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        (Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) n)
    simp_rw [hsum]
    have hlim : Filter.Tendsto
        (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1))
        Filter.atTop (nhds 1) := by
      convert tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
            Filter.atTop (nhds 0)) using 1 <;> norm_num
    exact hlim
