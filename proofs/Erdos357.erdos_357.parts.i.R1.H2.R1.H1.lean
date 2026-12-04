import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H2_R1
import Mathlib

lemma OMA_aux_ceil_bound (ε : ℝ) (hε : 0 < ε) (N c : ℕ)
    (h : (⌈1 / ε⌉₊ + 1) * N ≤ c) : (N : ℝ) ≤ ε * c := by
  have h2 : ((⌈1 / ε⌉₊ : ℝ) + 1) * (N : ℝ) ≤ (c : ℝ) := by exact_mod_cast h
  have h3 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h5 : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
  have h6 : ε * (1 / ε) ≤ ε * (⌈1 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left h3 hε.le
  have h4 : 1 ≤ ε * ((⌈1 / ε⌉₊ : ℝ) + 1) := by nlinarith
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_right h4 hN, mul_le_mul_of_nonneg_left h2 hε.le]

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1.H1 := by
  intro h j hj ε hε
  obtain ⟨C, hC⟩ := h j hj (⌈1 / ε⌉₊ + 1) (by omega)
  refine ⟨C, fun c hc k a ha hd => ?_⟩
  have h1 := hC c hc k a ha hd
  exact OMA_aux_ceil_bound ε hε _ c h1
