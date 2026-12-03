import OMAStatements.S_arxiv_2309_07879
import Mathlib

/-!
Write `z` for a stepsize in `(0, 1]`, `s` for the square root of `1 + (1 - z) ^ 2` and
`w = z (1 - z + s)` for the next stepsize. Comparing squares gives `0 < w ≤ 1` (the difference of
squares is `(1 - z) ^ 2`) and `1 + z - z ^ 2 + z ^ 3 ≤ s (1 + z ^ 2)` (the difference of squares is
`(1 - z) ^ 4`). The latter is equivalent to `(1 - w) / (1 + w) ≤ ((1 - z) / (1 + z)) ^ 2`, and
squaring gives the claim. All stepsizes lie in `(0, 1]` by induction.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  have lemA : ∀ z : ℝ, 0 < z → z ≤ 1 →
      0 < OMA.S_arxiv_2309_07879.nextSilver z ∧ OMA.S_arxiv_2309_07879.nextSilver z ≤ 1 ∧
      (1 - OMA.S_arxiv_2309_07879.nextSilver z) / (1 + OMA.S_arxiv_2309_07879.nextSilver z) ≤
        ((1 - z) / (1 + z)) ^ 2 := by
    intro z hz hz1
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (1 + (1 - z) ^ 2) := ⟨_, rfl⟩
    have hw : OMA.S_arxiv_2309_07879.nextSilver z = z * (1 - z + s) := by
      rw [hsdef]
      rfl
    have hs0 : 0 ≤ s := by
      rw [hsdef]
      exact Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 + (1 - z) ^ 2 := by
      rw [hsdef]
      exact Real.sq_sqrt (by positivity)
    have hs1 : 1 ≤ s := by
      by_contra hlt
      have hlt' : s < 1 := not_le.mp hlt
      nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hlt'.le), sq_nonneg (1 - z)]
    rw [hw]
    have hzs : (z * s) ^ 2 = z ^ 2 * (1 + (1 - z) ^ 2) := by rw [mul_pow, hs2]
    have hw1 : z * (1 - z + s) ≤ 1 := by
      by_contra hgt
      have hgt' : 1 < z * (1 - z + s) := not_le.mp hgt
      have h1 : 0 < z * s - (1 - z + z ^ 2) := by nlinarith
      have h2 : 0 < z * s + (1 - z + z ^ 2) := by
        nlinarith [mul_nonneg hz.le hs0, pow_pos hz 2]
      nlinarith [mul_pos h1 h2, sq_nonneg (1 - z)]
    have hw0 : 0 < z * (1 - z + s) := mul_pos hz (by linarith)
    have key3 : 1 + z - z ^ 2 + z ^ 3 ≤ s * (1 + z ^ 2) := by
      by_contra hlt
      have hlt' : s * (1 + z ^ 2) < 1 + z - z ^ 2 + z ^ 3 := not_le.mp hlt
      have hS0 : 0 ≤ s * (1 + z ^ 2) := mul_nonneg hs0 (by positivity)
      have hsum : 0 < (1 + z - z ^ 2 + z ^ 3) + s * (1 + z ^ 2) := by linarith
      have hprod := mul_pos (sub_pos.mpr hlt') hsum
      have hS2 : (s * (1 + z ^ 2)) ^ 2 = (1 + (1 - z) ^ 2) * (1 + z ^ 2) ^ 2 := by
        rw [mul_pow, hs2]
      nlinarith [hprod, hS2, sq_nonneg ((1 - z) ^ 2)]
    have h1w : 0 < 1 + z * (1 - z + s) := by linarith
    have h1z : 0 < (1 + z) ^ 2 := by positivity
    refine ⟨hw0, hw1, ?_⟩
    rw [div_pow, div_le_div_iff₀ h1w h1z]
    nlinarith [mul_nonneg hz.le (sub_nonneg.mpr key3)]
  intro κ hκ
  have hinv : ∀ i : ℕ, 0 < OMA.S_arxiv_2309_07879.silver κ i ∧
      OMA.S_arxiv_2309_07879.silver κ i ≤ 1 := by
    intro i
    induction i with
    | zero =>
      show 0 < 1 / κ ∧ 1 / κ ≤ 1
      exact ⟨one_div_pos.mpr (by linarith), (div_le_one (by linarith)).mpr hκ⟩
    | succ i ih =>
      show 0 < OMA.S_arxiv_2309_07879.nextSilver (OMA.S_arxiv_2309_07879.silver κ i) ∧
        OMA.S_arxiv_2309_07879.nextSilver (OMA.S_arxiv_2309_07879.silver κ i) ≤ 1
      exact ⟨(lemA _ ih.1 ih.2).1, (lemA _ ih.1 ih.2).2.1⟩
  intro i
  obtain ⟨h0, h1, h2⟩ := lemA _ (hinv i).1 (hinv i).2
  show ((1 - OMA.S_arxiv_2309_07879.nextSilver (OMA.S_arxiv_2309_07879.silver κ i)) /
      (1 + OMA.S_arxiv_2309_07879.nextSilver (OMA.S_arxiv_2309_07879.silver κ i))) ^ 2 ≤
    (((1 - OMA.S_arxiv_2309_07879.silver κ i) / (1 + OMA.S_arxiv_2309_07879.silver κ i)) ^ 2) ^ 2
  exact pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h2 2
