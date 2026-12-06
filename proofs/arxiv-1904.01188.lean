import OMAStatements.S_arxiv_1904_01188

namespace OMA.Sol1904

open OMA.S_arxiv_1904_01188

lemma sinh_prod_exp (K M m : ℝ) :
    4 * (Real.sinh (K * (1 - M)) * Real.sinh (K * m)) =
      Real.exp K * Real.exp (-K * (M - m)) + Real.exp (-K) * Real.exp (K * (M - m)) -
        Real.exp K * Real.exp (-K * (M + m)) - Real.exp (-K) * Real.exp (K * (M + m)) := by
  have h1 : Real.exp K * Real.exp (-K * (M - m)) =
      Real.exp (K * (1 - M)) * Real.exp (K * m) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-K) * Real.exp (K * (M - m)) =
      Real.exp (-(K * (1 - M))) * Real.exp (-(K * m)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp K * Real.exp (-K * (M + m)) =
      Real.exp (K * (1 - M)) * Real.exp (-(K * m)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-K) * Real.exp (K * (M + m)) =
      Real.exp (-(K * (1 - M))) * Real.exp (K * m) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h1, h2, h3, h4, Real.sinh_eq, Real.sinh_eq]
  ring

lemma greenKernel_neg (k y z : ℝ) : greenKernel (-k) y z = greenKernel k y z := by
  unfold greenKernel
  simp only [neg_mul, Real.sinh_neg, mul_neg, neg_neg]

lemma greenKernel_abs (k y z : ℝ) : greenKernel |k| y z = greenKernel k y z := by
  rcases le_total 0 k with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, greenKernel_neg]

lemma greenKernel_exp (K y z : ℝ) :
    greenKernel K y z =
      (Real.exp K * Real.exp (-K * |y - z|) +
        Real.exp (-K) * Real.exp (K * |y - z|) -
        Real.exp K * Real.exp (-K * (y + z)) -
        Real.exp (-K) * Real.exp (K * (y + z))) /
        (4 * K * Real.sinh K) := by
  have hs : y + z = max y z + min y z := by rw [add_comm (max y z), min_add_max]
  have hd : |y - z| = max y z - min y z := by rw [max_comm, min_comm, max_sub_min_eq_abs]
  rw [hd, hs, ← sinh_prod_exp, mul_assoc 4 K, mul_div_mul_left _ _ four_ne_zero]
  rfl

end OMA.Sol1904

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_01188.main := by
  intro k _ y z _ _
  rw [← OMA.Sol1904.greenKernel_abs, OMA.Sol1904.greenKernel_exp]
