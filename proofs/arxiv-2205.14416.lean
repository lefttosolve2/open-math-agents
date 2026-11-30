import OMAStatements.S_arxiv_2205_14416

open OMA.S_arxiv_2205_14416

namespace OMA.P_arxiv_2205_14416
end OMA.P_arxiv_2205_14416

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := by
  intro q z w hq hz hw hzw
  have hre : ∀ u : ℂ, 0 ≤ u.re → ((q : ℂ) + u).re = q + u.re := by
    intro u _; simp
  have hns : ∀ u : ℂ, 0 ≤ u.re → q ≤ ‖(q : ℂ) + u‖ := by
    intro u hu
    have h1 := Complex.re_le_norm ((q : ℂ) + u)
    rw [hre u hu] at h1; linarith
  have hpos : ∀ u : ℂ, 0 ≤ u.re → 0 < Complex.normSq ((q : ℂ) + u) := by
    intro u hu
    rw [Complex.normSq_eq_norm_sq]
    have h5 : 0 < ‖(q : ℂ) + u‖ := lt_of_lt_of_le hq (hns u hu)
    positivity
  rw [one_div, one_div, Complex.inv_re, Complex.inv_re, hre z hz, hre w hw]
  have hz0 := hpos z hz
  have hw0 := hpos w hw
  rw [div_le_iff₀ hz0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hw0]
  -- |q+w| ≤ |q+z| + |z-w| ≤ |q+z| + q ≤ 2|q+z|
  have hnorm : ‖(q : ℂ) + w‖ ≤ 2 * ‖(q : ℂ) + z‖ := by
    have : (q : ℂ) + w = ((q : ℂ) + z) - (z - w) := by ring
    rw [this]
    have h2 := norm_sub_le ((q : ℂ) + z) (z - w)
    have h3 := hns z hz
    linarith
  have hsq : Complex.normSq ((q : ℂ) + w) ≤ 4 * Complex.normSq ((q : ℂ) + z) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have h0 : 0 ≤ ‖(q : ℂ) + w‖ := norm_nonneg _
    nlinarith
  -- q + Re z = q + Re w + Re(z-w) ≤ 2(q + Re w)
  have hreal : q + z.re ≤ 2 * (q + w.re) := by
    have h4 : (z - w).re ≤ ‖z - w‖ := Complex.re_le_norm _
    simp at h4
    linarith
  have hA : 0 ≤ q + z.re := by linarith
  have hB : 0 ≤ q + w.re := by linarith
  nlinarith [mul_le_mul hreal hsq (Complex.normSq_nonneg _) (by linarith)]
