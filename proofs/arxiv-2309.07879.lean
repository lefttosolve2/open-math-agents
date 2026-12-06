import OMAStatements.S_arxiv_2309_07879
import Mathlib

namespace OMA.P_arxiv_2309_07879

open OMA.S_arxiv_2309_07879

lemma nextSilver_pos_le_one {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 < nextSilver z ∧ nextSilver z ≤ 1 := by
  dsimp [nextSilver]
  set s := Real.sqrt (1 + (1 - z) ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + (1 - z) ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 - z)])
  refine ⟨mul_pos hz0 (by linarith), ?_⟩
  have h_pos : 0 < 1 - z * (1 - z) := by nlinarith [sq_nonneg (z - 1 / 2)]
  have hzs : z * s ≤ 1 - z * (1 - z) := by
    by_contra hlt
    push_neg at hlt
    have hsq : (1 - z * (1 - z)) ^ 2 < (z * s) ^ 2 := by
      nlinarith [mul_nonneg hz0.le hs0]
    have hid : (1 - z * (1 - z)) ^ 2 - (z * s) ^ 2 = (1 - z) ^ 2 := by
      rw [mul_pow, hs2]
      ring
    nlinarith [sq_nonneg (1 - z)]
  linarith

lemma silver_pos_le_one (κ : ℝ) (hκ : 1 ≤ κ) :
    ∀ i : ℕ, 0 < silver κ i ∧ silver κ i ≤ 1
  | 0 => by
    dsimp [silver]
    exact ⟨div_pos one_pos (by linarith), div_le_one_of_le₀ hκ (by linarith)⟩
  | i + 1 => nextSilver_pos_le_one (silver_pos_le_one κ hκ i).1 (silver_pos_le_one κ hκ i).2

theorem main : ∀ (κ : ℝ), 1 ≤ κ → ∀ i : ℕ, rate κ (i + 1) ≤ (rate κ i) ^ 2 := by
  intro κ hκ i
  obtain ⟨hz0, hz1⟩ := silver_pos_le_one κ hκ i
  set z := silver κ i
  obtain ⟨hz'0, hz'1⟩ := nextSilver_pos_le_one hz0 hz1
  change ((1 - nextSilver z) / (1 + nextSilver z)) ^ 2 ≤ (((1 - z) / (1 + z)) ^ 2) ^ 2
  have h_core : (1 - nextSilver z) / (1 + nextSilver z) ≤ ((1 - z) / (1 + z)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
    dsimp [nextSilver]
    set s := Real.sqrt (1 + (1 - z) ^ 2)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 + (1 - z) ^ 2 := Real.sq_sqrt (by positivity)
    have hs_ge : 2 ≤ (1 - z + s) * (1 + z ^ 2) := by
      by_contra hlt
      push_neg at hlt
      have h_lhs_nonneg : 0 ≤ s * (1 + z ^ 2) := mul_nonneg hs0 (by positivity)
      have h_rhs_gt : s * (1 + z ^ 2) < 2 - (1 - z) * (1 + z ^ 2) := by linarith
      have hsq : (s * (1 + z ^ 2)) ^ 2 < (2 - (1 - z) * (1 + z ^ 2)) ^ 2 := by
        nlinarith
      have hid : (s * (1 + z ^ 2)) ^ 2 - (2 - (1 - z) * (1 + z ^ 2)) ^ 2 = (1 - z) ^ 4 := by
        rw [mul_pow, hs2]
        ring
      have h4 : 0 ≤ (1 - z) ^ 4 := by positivity
      linarith
    have hid2 :
        (1 - z) ^ 2 * (1 + z * (1 - z + s)) - (1 - z * (1 - z + s)) * (1 + z) ^ 2 =
          2 * z * ((1 - z + s) * (1 + z ^ 2) - 2) := by
      ring
    nlinarith
  have h_nonneg1 : 0 ≤ (1 - nextSilver z) / (1 + nextSilver z) :=
    div_nonneg (by linarith) (by linarith)
  nlinarith

end OMA.P_arxiv_2309_07879

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := OMA.P_arxiv_2309_07879.main
