import OMAReductions.R_Erdos912_erdos_912_R1_H2_R1

/-!
Bridge for the cleared-denominator Cauchy reduction of Erdős Problem 912.

Write `g n = (n / log n)^(1/2)`, which is positive for `n ≥ 2`. Dividing the hypothesis
`m * |h j * g k - h k * g j| ≤ g j * g k` by `g j * g k` gives `|h j / g j - h k / g k| ≤ 1 / m`
for all `N ≤ j ≤ k`. So the ratio `h n / g n` is a Cauchy sequence of reals, and it converges
because `ℝ` is complete.
-/

namespace Erdos912Bridge

open Filter Topology

lemma g_pos' (n : ℕ) (hn : 2 ≤ n) : 0 < ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos hn'
  exact Real.rpow_pos_of_pos (div_pos (by linarith) hlog) _

lemma ratio_bound (m hj hk gj gk : ℝ) (hgj : 0 < gj) (hgk : 0 < gk)
    (h : m * |hj * gk - hk * gj| ≤ gj * gk) : m * |hj / gj - hk / gk| ≤ 1 := by
  have hprod : 0 < gj * gk := mul_pos hgj hgk
  have heq : hj * gk - hk * gj = (hj / gj - hk / gk) * (gj * gk) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hprod, ← mul_assoc] at h
  have h' : m * |hj / gj - hk / gk| * (gj * gk) ≤ 1 * (gj * gk) := by rw [one_mul]; exact h
  exact le_of_mul_le_mul_right h' hprod

end Erdos912Bridge

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos912_erdos_912_R1_H2_R1.H1 := by
  intro hC
  set r : ℕ → ℝ := fun n => (Erdos912.h n : ℝ) / ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ) with hr
  have hcs : CauchySeq r := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN2, hN⟩ := hC (m + 1) (by omega)
    refine ⟨N, fun n hn => ?_⟩
    have hb := Erdos912Bridge.ratio_bound _ _ _ _ _ (Erdos912Bridge.g_pos' N hN2)
      (Erdos912Bridge.g_pos' n (le_trans hN2 hn)) (hN N n le_rfl hn)
    rw [Real.dist_eq, abs_sub_comm]
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have : |r N - r n| ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hm1, mul_comm]; exact hb
    push_cast at this hm
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  exact ⟨L, hL⟩
