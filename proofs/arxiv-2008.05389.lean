import OMAStatements.S_arxiv_2008_05389
import Mathlib

open Filter
open scoped BigOperators
open OMA.S_arxiv_2008_05389

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_05389.main := by
  intro r t φ i hr ht _hi _hi0 hφ
  have hterm_ge : ∀ k : ℕ,
      2 / r ≤
        (∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j)) +
          2 / (r * Real.cos (φ (i (k + 1)))) := by
    intro k
    have hinner_nonneg :
        0 ≤ ∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j) := by
      apply Finset.sum_nonneg
      intro j _hj
      exact le_of_lt (sub_pos.mpr (ht (Nat.lt_succ_self j)))
    have hcospos : 0 < Real.cos (φ (i (k + 1))) :=
      Real.cos_pos_of_mem_Ioo (hφ k)
    have h2cos : 2 * Real.cos (φ (i (k + 1))) ≤ 2 := by
      nlinarith [Real.cos_le_one (φ (i (k + 1)))]
    have hdenpos : 0 < r * Real.cos (φ (i (k + 1))) :=
      mul_pos hr hcospos
    have hterm :
        2 / r ≤ 2 / (r * Real.cos (φ (i (k + 1)))) := by
      calc
        2 / r =
            (2 * Real.cos (φ (i (k + 1)))) /
              (r * Real.cos (φ (i (k + 1)))) := by
          rw [mul_div_mul_right (2 : ℝ) r (ne_of_gt hcospos)]
        _ ≤ 2 / (r * Real.cos (φ (i (k + 1)))) := by
          exact div_le_div_of_nonneg_right h2cos hdenpos.le
    calc
      2 / r ≤ 2 / (r * Real.cos (φ (i (k + 1)))) := hterm
      _ = 0 + 2 / (r * Real.cos (φ (i (k + 1)))) := by rw [zero_add]
      _ ≤ (∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j)) +
            2 / (r * Real.cos (φ (i (k + 1)))) := by
        exact add_le_add hinner_nonneg (le_refl _)
  have h_lower : ∀ n : ℕ,
      (n : ℝ) * (2 / r) ≤
        ∑ k ∈ Finset.range n,
          ((∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j)) +
            2 / (r * Real.cos (φ (i (k + 1))))) := by
    intro n
    calc
      (n : ℝ) * (2 / r) =
          ∑ k ∈ Finset.range n, (2 / r) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n,
          ((∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j)) +
            2 / (r * Real.cos (φ (i (k + 1))))) := by
        exact Finset.sum_le_sum (fun k _hk => hterm_ge k)
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) * (2 / r)) atTop atTop := by
    have hpos : 0 < (2 / r) := div_pos (by norm_num) hr
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    exact hnat.atTop_mul_const hpos
  exact tendsto_atTop_mono h_lower hbase
