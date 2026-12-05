import OMAStatements.S_arxiv_2309_07879
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  intro κ hκ
  have stepfact : ∀ z : ℝ, 0 < z → z ≤ 1 →
      0 < OMA.S_arxiv_2309_07879.nextSilver z ∧ OMA.S_arxiv_2309_07879.nextSilver z ≤ 1 ∧
      2 * z ≤ OMA.S_arxiv_2309_07879.nextSilver z * (1 + z ^ 2) := by
    intro z hz0 hz1
    unfold OMA.S_arxiv_2309_07879.nextSilver
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (1 + (1 - z) ^ 2) := ⟨_, rfl⟩
    rw [← hs]
    have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr (by positivity)
    have hs2 : s ^ 2 = 1 + (1 - z) ^ 2 := by rw [hs]; exact Real.sq_sqrt (by positivity)
    have hz2 : 0 < z ^ 2 := by positivity
    have hzs : 0 < z * s := mul_pos hz0 hs0
    refine ⟨?_, ?_, ?_⟩
    · have : 0 < 1 - z + s := by linarith
      positivity
    · by_contra h
      push_neg at h
      have e : (z * s) ^ 2 = z ^ 2 * (1 + (1 - z) ^ 2) := by rw [mul_pow, hs2]
      have h1 : 0 < z * s - (1 - z + z ^ 2) := by nlinarith
      have h2 : 0 < z * s + (1 - z + z ^ 2) := by nlinarith
      nlinarith [mul_pos h1 h2, sq_nonneg (1 - z)]
    · have c3 : 2 ≤ (1 - z + s) * (1 + z ^ 2) := by
        by_contra h
        push_neg at h
        have e : (s * (1 + z ^ 2)) ^ 2 = (1 + (1 - z) ^ 2) * (1 + z ^ 2) ^ 2 := by
          rw [mul_pow, hs2]
        have hsD : 0 < s * (1 + z ^ 2) := by positivity
        have h1 : 0 < 2 - (1 - z) * (1 + z ^ 2) - s * (1 + z ^ 2) := by nlinarith
        have h2 : 0 < 2 - (1 - z) * (1 + z ^ 2) + s * (1 + z ^ 2) := by nlinarith
        nlinarith [mul_pos h1 h2, sq_nonneg ((1 - z) ^ 2)]
      nlinarith [mul_le_mul_of_nonneg_left c3 hz0.le]
  have inv : ∀ i, 0 < OMA.S_arxiv_2309_07879.silver κ i ∧
      OMA.S_arxiv_2309_07879.silver κ i ≤ 1 := by
    intro i
    induction i with
    | zero =>
      show 0 < 1 / κ ∧ 1 / κ ≤ 1
      have hκ0 : 0 < κ := by linarith
      exact ⟨by positivity, by rw [div_le_one hκ0]; exact hκ⟩
    | succ n ih =>
      have h3 := stepfact _ ih.1 ih.2
      exact ⟨h3.1, h3.2.1⟩
  intro i
  obtain ⟨h0, h1⟩ := inv i
  obtain ⟨g0, g1, g2⟩ := stepfact _ h0 h1
  have hsucc : OMA.S_arxiv_2309_07879.silver κ (i + 1) =
      OMA.S_arxiv_2309_07879.nextSilver (OMA.S_arxiv_2309_07879.silver κ i) := rfl
  unfold OMA.S_arxiv_2309_07879.rate
  rw [hsucc]
  clear hsucc
  generalize OMA.S_arxiv_2309_07879.nextSilver (OMA.S_arxiv_2309_07879.silver κ i) = z' at *
  generalize OMA.S_arxiv_2309_07879.silver κ i = z at *
  have ha : 0 ≤ (1 - z') / (1 + z') := div_nonneg (by linarith) (by linarith)
  have hb : (1 - z') / (1 + z') ≤ ((1 - z) / (1 + z)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [g2]
  exact pow_le_pow_left₀ ha hb 2
