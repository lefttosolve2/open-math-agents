import OMAStatements.S_arxiv_2309_07879

namespace OMA.P_arxiv_2309_07879

open OMA.S_arxiv_2309_07879

private lemma nextSilver_pos {z : ℝ} (hz : 0 < z) : 0 < nextSilver z := by
  unfold nextSilver
  have h1 : 1 - z < Real.sqrt (1 + (1 - z) ^ 2) := by
    have hsq : (1 - z) ^ 2 < 1 + (1 - z) ^ 2 := by linarith
    have hlt : |1 - z| < Real.sqrt (1 + (1 - z) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    exact lt_of_le_of_lt (le_abs_self _) hlt
  have hpos : 0 < 1 - z + Real.sqrt (1 + (1 - z) ^ 2) := by
    have hsq : |1 - z| < Real.sqrt (1 + (1 - z) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_le_abs (1 - z)]
  exact mul_pos hz hpos

private lemma nextSilver_le_one {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) : nextSilver z ≤ 1 := by
  unfold nextSilver
  -- `z * (1 - z + √(1 + (1-z)^2)) ≤ 1 ↔ √(1 + (1-z)^2) ≤ 1/z - (1 - z)`
  -- Check `(1/z - (1-z))^2 - (1 + (1-z)^2) = (1 - z)^2 (1/z^2 + 2/z - ...)` — wait:
  -- `(1 - z*(1-z))^2 - z^2*(1 + (1-z)^2) = 1 - 2 z(1-z) + z^2(1-z)^2 - z^2 - z^2(1-z)^2 = 1 - 2z + z^2 = (1-z)^2 ≥ 0`!!
  have hsq : (z * Real.sqrt (1 + (1 - z) ^ 2)) ^ 2 ≤ (1 - z * (1 - z)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hrhs : 0 ≤ 1 - z * (1 - z) := by nlinarith
  have hle : z * Real.sqrt (1 + (1 - z) ^ 2) ≤ 1 - z * (1 - z) := by
    nlinarith [mul_nonneg hz0.le (Real.sqrt_nonneg (1 + (1 - z) ^ 2))]
  linarith

private lemma silver_bounds {κ : ℝ} (hκ : 1 ≤ κ) : ∀ i : ℕ, 0 < silver κ i ∧ silver κ i ≤ 1 := by
  intro i
  induction i with
  | zero =>
    simp only [silver]
    exact ⟨div_pos one_pos (by linarith), div_le_one_of_le₀ hκ (by linarith)⟩
  | succ i ih =>
    simp only [silver]
    exact ⟨nextSilver_pos ih.1, nextSilver_le_one ih.1 ih.2⟩

theorem solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  intro κ hκ i
  obtain ⟨hz0, hz1⟩ := silver_bounds hκ i
  set z := silver κ i
  set s := Real.sqrt (1 + (1 - z) ^ 2)
  set w := nextSilver z
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + (1 - z) ^ 2 := Real.sq_sqrt (by positivity)
  have hw_eq : w = z * (1 - z + s) := rfl
  have hw0 : 0 < w := nextSilver_pos hz0
  have hw1 : w ≤ 1 := nextSilver_le_one hz0 hz1
  -- We want `((1 - w) / (1 + w))^2 ≤ ((1 - z) / (1 + z))^4`, i.e.,
  -- since `0 ≤ (1 - w)/(1 + w)` and `0 ≤ ((1 - z)/(1 + z))^2`,
  -- `(1 - w) / (1 + w) ≤ (1 - z)^2 / (1 + z)^2`
  -- `↔ (1 - w) * (1 + z)^2 ≤ (1 + w) * (1 - z)^2`
  -- `↔ (1 + z)^2 - (1 - z)^2 ≤ w * ((1 + z)^2 + (1 - z)^2)`
  -- `↔ 4 z ≤ w * (2 + 2 z^2) = 2 w (1 + z^2)`
  -- `↔ 2 z ≤ w (1 + z^2) = z (1 - z + s)(1 + z^2)`
  -- `↔ 2 ≤ (1 - z + s)(1 + z^2)`!!
  -- Check: `s * (1 + z^2) ≥ 2 - (1 - z)(1 + z^2) = 1 + z - z^2 + z^3`!
  -- Square both sides:
  -- `s^2 (1 + z^2)^2 - (1 + z - z^2 + z^3)^2`
  -- `= (1 + (1-z)^2)(1 + z^2)^2 - (1 + z - z^2 + z^3)^2`
  -- `= (2 - 2z + z^2)(1 + 2z^2 + z^4) - (1 + z - z^2 + z^3)^2`
  -- `= 2 - 2z + 5z^2 - 4z^3 + 4z^4 - 2z^5 + z^6 - (1 + 2z - z^2 + 0z^3 + 3z^4 - 2z^5 + z^6)`
  -- `= 1 - 4z + 6z^2 - 4z^3 + z^4 = (1 - z)^4 ≥ 0`!!!!
  have hmain_ineq : 2 ≤ (1 - z + s) * (1 + z ^ 2) := by
    have hsq_diff : (1 + z - z ^ 2 + z ^ 3) ^ 2 ≤ (s * (1 + z ^ 2)) ^ 2 := by
      rw [mul_pow, hs_sq]
      nlinarith [sq_nonneg ((1 - z) ^ 2)]
    have hs_bound : 1 + z - z ^ 2 + z ^ 3 ≤ s * (1 + z ^ 2) := by
      have hpos_rhs : 0 ≤ s * (1 + z ^ 2) := by positivity
      nlinarith
    nlinarith
  have hkey : (1 - w) * (1 + z) ^ 2 ≤ (1 + w) * (1 - z) ^ 2 := by
    have : 2 * z ≤ w * (1 + z ^ 2) := by
      rw [hw_eq]
      nlinarith
    nlinarith
  have hfrac : (1 - w) / (1 + w) ≤ ((1 - z) / (1 + z)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
    simpa [mul_comm] using hkey
  have hnn : 0 ≤ (1 - w) / (1 + w) := div_nonneg (by linarith) (by linarith)
  show ((1 - w) / (1 + w)) ^ 2 ≤ (((1 - z) / (1 + z)) ^ 2) ^ 2
  nlinarith

end OMA.P_arxiv_2309_07879

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main :=
  OMA.P_arxiv_2309_07879.solution
