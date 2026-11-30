import OMAStatements.S_arxiv_1809_06451

open OMA.S_arxiv_1809_06451

namespace OMA.P_arxiv_1809_06451

lemma target_eq (q k : ℝ) (hq : 3 ≤ q) (hk : q ≤ k) :
    target q k = (q - 1) / q * (k ^ 2 / (k ^ 2 - 2 * k + q - 1)) := by
  have hk0 : 0 < k := by linarith
  have hd : 0 < k ^ 2 - 2 * k + q - 1 := by nlinarith
  have hd' : k - (k - q + 1) / k - 1 = (k ^ 2 - 2 * k + q - 1) / k := by
    field_simp; ring
  unfold target
  rw [hd']
  have hq0 : 0 < q := by linarith
  field_simp

end OMA.P_arxiv_1809_06451

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451.main := by
  intro q hq
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    rw [OMA.P_arxiv_1809_06451.target_eq _ _ hq3 hx, OMA.P_arxiv_1809_06451.target_eq _ _ hq3 hy]
    have hc : 0 < ((q:ℝ) - 1) / q := by
      apply div_pos <;> linarith
    apply mul_lt_mul_of_pos_left _ hc
    have hdx : 0 < x ^ 2 - 2 * x + q - 1 := by nlinarith
    have hdy : 0 < y ^ 2 - 2 * y + q - 1 := by nlinarith
    rw [div_lt_div_iff₀ hdy hdx]
    have hxy1 : (q:ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx (by linarith)
    have hxy2 : (q:ℝ) * x ≤ y * x := mul_le_mul_of_nonneg_right hy (by linarith)
    have : 0 < (y - x) * (2 * x * y - (q - 1) * (x + y)) := by
      apply mul_pos (by linarith)
      nlinarith
    nlinarith
  · rw [OMA.P_arxiv_1809_06451.target_eq _ _ hq3 le_rfl]
    have h1 : 0 < (q:ℝ) ^ 2 - q - 1 := by nlinarith
    have h2 : 0 < (q:ℝ) ^ 2 - 2 * q + q - 1 := by nlinarith
    have hq0 : (0:ℝ) < q := by linarith
    rw [show (q:ℝ) ^ 2 - 2 * q + q - 1 = q ^ 2 - q - 1 by ring]
    have hne : (q:ℝ) ^ 2 - q - 1 ≠ 0 := h1.ne'
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    have e : (1 + 1 / ((q:ℝ) ^ 2 - q - 1)) * (q * (q ^ 2 - q - 1)) = q * (q ^ 2 - q - 1) + q := by
      rw [add_mul, one_mul, one_div, mul_comm (q:ℝ), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [e]; ring
