import OMAStatements.S_arxiv_2302_14588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588.main := by
  intro lam hlam M
  have hM : (0 : ℝ) ≤ (M : ℝ) := M.coe_nonneg
  refine ⟨(lam + 1) * (M : ℝ) + lam + 3, by positivity, ?_⟩
  intro n f hf x y a b hxa hyb
  unfold OMA.S_arxiv_2302_14588.separation
  have hlip : f x - f y ≤ (M : ℝ) * dist x y := by
    have h1 := hf.dist_le_mul x y
    rw [Real.dist_eq] at h1
    exact le_trans (le_abs_self _) h1
  have hd0 : 0 ≤ dist x y := dist_nonneg
  generalize dist x y = d at hlip hd0 ⊢
  -- t = h / lam, where h = a - f x > 0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (a - f x) / lam := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) hlam
  have hta : a - f x = t * lam := by rw [ht]; field_simp
  have ha' : f x + (f x - a) / lam = f x - t := by rw [ht]; ring
  rw [ha']
  have hD'0 : 0 ≤ Real.sqrt (d ^ 2 + (f x - t - b) ^ 2) := Real.sqrt_nonneg _
  have hdD : d ≤ Real.sqrt (d ^ 2 + (f x - t - b) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (f x - t - b)])
  have heD : |f x - t - b| ≤ Real.sqrt (d ^ 2 + (f x - t - b) ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg d])
  generalize Real.sqrt (d ^ 2 + (f x - t - b) ^ 2) = D' at hD'0 hdD heD ⊢
  have hF1 : Real.sqrt (d ^ 2 + (a - b) ^ 2) ≤ d + |a - b| := by
    rw [← sq_abs (a - b)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (a - b)]
  -- t < e' + M d
  have h1 : t < |f x - t - b| + (M : ℝ) * d := by
    have h2 : b - (f x - t) ≤ |f x - t - b| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  -- e ≤ t * lam + t + e'
  have he : |a - b| ≤ t * lam + t + |f x - t - b| := by
    have h2 := abs_sub_le a (f x - t) b
    have h3 : |a - (f x - t)| = t * lam + t := by
      rw [abs_of_nonneg (by nlinarith)]; linarith
    linarith
  have h3 : t * (lam + 1) ≤ (|f x - t - b| + (M : ℝ) * d) * (lam + 1) :=
    mul_le_mul_of_nonneg_right h1.le (by linarith)
  have h4 : (M : ℝ) * d ≤ (M : ℝ) * D' := mul_le_mul_of_nonneg_left hdD hM
  have h5 : (lam + 1) * ((M : ℝ) * d) ≤ (lam + 1) * ((M : ℝ) * D') :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : (lam + 2) * |f x - t - b| ≤ (lam + 2) * D' :=
    mul_le_mul_of_nonneg_left heD (by linarith)
  nlinarith
