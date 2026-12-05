import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1

/-!
Bridge step: if for every `k ≥ 1` eventually `k * B₂(n(n+1)(n+2)) ≤ n^3` in `ℕ`, then
`B₂(∏_{m ∈ [n, n+2]} m) / n^3 → 0` in `ℝ`. We unfold the product over `Icc n (n+2)` to
`n * (n+1) * (n+2)`, and for a given `ε > 0` pick `k` with `1/(k+1) < ε`; the hypothesis then
bounds the (nonnegative) ratio by `1/(k+1)` for all large `n`.
-/

namespace Erdos935Bridge

open Filter

lemma prod_Icc_three (n : ℕ) : ∏ m ∈ Finset.Icc n (n + 2), m = n * (n + 1) * (n + 2) := by
  rw [show n + 2 = (n + 1) + 1 by ring, Finset.prod_Icc_succ_top (by omega),
    Finset.prod_Icc_succ_top (by omega), Finset.Icc_self, Finset.prod_singleton]

end Erdos935Bridge

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h (k + 1) (by omega)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hb := hN n hnN
  rw [Erdos935Bridge.prod_Icc_three]
  set b := Erdos367.B 2 (n * (n + 1) * (n + 2))
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hbR : ((k : ℝ) + 1) * (b : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hb
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h0 : 0 ≤ (b : ℝ) / (n : ℝ) ^ 3 := by positivity
  have hle : (b : ℝ) / (n : ℝ) ^ 3 ≤ 1 / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ hnpos hk1]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith
