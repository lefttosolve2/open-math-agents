import OMAStatements.S_arxiv_2309_07879

open OMA.S_arxiv_2309_07879 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  intro κ hκ
  have hstep : ∀ z : ℝ, 0 < z → z ≤ 1 → 0 < nextSilver z ∧ nextSilver z ≤ 1 := by
    intro z h0 h1
    unfold nextSilver
    have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + (1 - z) ^ 2)
    have hs0 := Real.sqrt_nonneg (1 + (1 - z) ^ 2)
    set s := Real.sqrt (1 + (1 - z) ^ 2)
    have hs1 : 1 ≤ s := by nlinarith
    constructor
    · exact mul_pos h0 (by linarith)
    · nlinarith [sq_nonneg (1 - z + s - 1)]
  have hinv : ∀ i, 0 < silver κ i ∧ silver κ i ≤ 1 := by
    intro i
    induction i with
    | zero =>
      show 0 < 1 / κ ∧ 1 / κ ≤ 1
      exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hκ⟩
    | succ i ih => exact hstep _ ih.1 ih.2
  intro i
  obtain ⟨h0, h1⟩ := hinv i
  obtain ⟨h0', h1'⟩ := hinv (i + 1)
  unfold rate
  have e : silver κ (i + 1) = nextSilver (silver κ i) := rfl
  rw [e] at h0' h1' ⊢
  set z := silver κ i
  have hfrac : (1 - nextSilver z) / (1 + nextSilver z) ≤ ((1 - z) / (1 + z)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
    have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + (1 - z) ^ 2)
    have hs0 := Real.sqrt_nonneg (1 + (1 - z) ^ 2)
    unfold nextSilver
    set s := Real.sqrt (1 + (1 - z) ^ 2)
    have hu : 0 < (1 - z) + s := by nlinarith
    have hT : ((1 - z) ^ 2 * (1 + z * (1 - z + s)) - (1 - z * (1 - z + s)) * (1 + z) ^ 2) *
        (2 * ((1 - z) + s)) = ((1 - z) + s - 1) ^ 4 * z +
        ((1 - z) - 1) * (s ^ 2 + 4 * s * (1 - z) - 4 * s + 3 * (1 - z) ^ 2 - 4 * (1 - z) - 1) *
          (s ^ 2 - 1 - (1 - z) ^ 2) := by ring
    have hz : s ^ 2 - 1 - (1 - z) ^ 2 = 0 := by rw [hs]; ring
    rw [hz, mul_zero, add_zero] at hT
    have hpos : 0 ≤ ((1 - z) + s - 1) ^ 4 * z := by positivity
    have : 0 ≤ (1 - z) ^ 2 * (1 + z * (1 - z + s)) - (1 - z * (1 - z + s)) * (1 + z) ^ 2 := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg (by linarith : (0:ℝ) < 2 * ((1 - z) + s))
      linarith
    linarith
  have hnn : 0 ≤ (1 - nextSilver z) / (1 + nextSilver z) := div_nonneg (by linarith) (by linarith)
  calc ((1 - nextSilver z) / (1 + nextSilver z)) ^ 2 ≤ (((1 - z) / (1 + z)) ^ 2) ^ 2 :=
        pow_le_pow_left₀ hnn hfrac 2
    _ = (((1 - z) / (1 + z)) ^ 2) ^ 2 := rfl
