import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3.H2 := by
  intro u hanti hnn hbdd δ hδ
  obtain ⟨C, hC⟩ := hbdd
  have hsum : Summable u := summable_of_sum_range_le hnn hC
  have htend : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, u i) atTop (nhds (∑' i, u i)) :=
    hsum.hasSum.tendsto_sum_nat
  have hcauchy := Metric.tendsto_atTop.mp htend (δ / 4) (by positivity)
  obtain ⟨N, hN⟩ := hcauchy
  filter_upwards [eventually_ge_atTop (2 * N + 2)] with j hj
  have hj2_ge : N ≤ j / 2 := by omega
  have h1 := hN (j / 2) hj2_ge
  have h2 := hN j (by omega)
  rw [Real.dist_eq] at h1 h2
  have hdiff : ∑ i ∈ Finset.Ico (j / 2) j, u i < δ / 2 := by
    have hsplit : ∑ i ∈ Finset.range (j / 2), u i + ∑ i ∈ Finset.Ico (j / 2) j, u i =
        ∑ i ∈ Finset.range j, u i :=
      Finset.sum_range_add_sum_Ico u (by omega : j / 2 ≤ j)
    have ha1 := abs_lt.mp h1
    have ha2 := abs_lt.mp h2
    linarith
  have hlow : ((j - j / 2 : ℕ) : ℝ) * u j ≤ ∑ i ∈ Finset.Ico (j / 2) j, u i := by
    calc ((j - j / 2 : ℕ) : ℝ) * u j
        = ∑ _i ∈ Finset.Ico (j / 2) j, u j := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Ico (j / 2) j, u i := by
          apply Finset.sum_le_sum
          intro i hi
          exact hanti (Finset.mem_Ico.mp hi).2.le
  have hge : (j : ℝ) / 2 ≤ ((j - j / 2 : ℕ) : ℝ) := by
    have : j ≤ 2 * (j - j / 2) := by omega
    have hR : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have huj : 0 ≤ u j := hnn j
  nlinarith
