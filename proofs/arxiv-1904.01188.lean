import OMAStatements.S_arxiv_1904_01188
import Mathlib

/-!
The kernel is even in k (sinh is odd), so we may replace k by K = |k| > 0. Writing p = max y z
and q = min y z, we have |y - z| = p - q and y + z = p + q. Expanding both sinh factors of the
numerator into exponentials, each of the four products is one of the four terms on the right,
and the identity follows after clearing the denominators.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_01188.main := by
  intro k hk y z _ _
  have hK : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hg : OMA.S_arxiv_1904_01188.greenKernel (k : ℝ) y z =
      OMA.S_arxiv_1904_01188.greenKernel |(k : ℝ)| y z := by
    rcases le_or_gt 0 (k : ℝ) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]
      simp only [OMA.S_arxiv_1904_01188.greenKernel, neg_mul, mul_neg, neg_neg, Real.sinh_neg]
  have hD : |y - z| = max y z - min y z ∧ y + z = max y z + min y z := by
    rcases le_total y z with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]
      constructor <;> ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
      constructor <;> ring
  rw [hg, hD.1, hD.2]
  simp only [OMA.S_arxiv_1904_01188.greenKernel]
  generalize |(k : ℝ)| = K at hK ⊢
  generalize max y z = p
  generalize min y z = q
  have hs : 0 < Real.sinh K := Real.sinh_pos_iff.mpr hK
  rw [Real.sinh_eq (K * (1 - p)), Real.sinh_eq (K * q)]
  have h1 : Real.exp (K * (1 - p)) * Real.exp (K * q) = Real.exp K * Real.exp (-K * (p - q)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(K * (1 - p))) * Real.exp (-(K * q)) =
      Real.exp (-K) * Real.exp (K * (p - q)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (K * (1 - p)) * Real.exp (-(K * q)) =
      Real.exp K * Real.exp (-K * (p + q)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (-(K * (1 - p))) * Real.exp (K * q) =
      Real.exp (-K) * Real.exp (K * (p + q)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [div_eq_div_iff (mul_pos hK hs).ne' (mul_pos (mul_pos (by norm_num) hK) hs).ne']
  linear_combination (K * Real.sinh K) * (h1 + h2 - h3 - h4)
