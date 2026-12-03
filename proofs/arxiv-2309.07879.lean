import OMAStatements.S_arxiv_2309_07879
import Mathlib

open OMA.S_arxiv_2309_07879

theorem OMA.key (z : ℝ) (h0 : 0 < z) (h1 : z ≤ 1) :
    1 + z - z^2 + z^3 ≤ Real.sqrt (1 + (1 - z)^2) * (1 + z^2) := by
  have hs := Real.sqrt_nonneg (1 + (1 - z)^2)
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 1 + (1 - z)^2 by positivity)
  set s := Real.sqrt (1 + (1 - z)^2)
  by_contra h
  push_neg at h
  have hq : 0 ≤ s * (1 + z^2) := by positivity
  have : (s * (1 + z^2))^2 < (1 + z - z^2 + z^3)^2 := by
    apply pow_lt_pow_left₀ h hq (by norm_num)
  nlinarith [pow_two_nonneg ((z-1)^2)]

theorem OMA.bnd (z : ℝ) (h0 : 0 < z) (h1 : z ≤ 1) :
    0 < z * (1 - z + Real.sqrt (1 + (1 - z)^2)) ∧ z * (1 - z + Real.sqrt (1 + (1 - z)^2)) ≤ 1 := by
  have hs := Real.sqrt_nonneg (1 + (1 - z)^2)
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 1 + (1 - z)^2 by positivity)
  have hsp : 0 < Real.sqrt (1 + (1 - z)^2) := Real.sqrt_pos.mpr (by positivity)
  set s := Real.sqrt (1 + (1 - z)^2)
  constructor
  · apply mul_pos h0; linarith
  · have : z * s ≤ 1 - z + z^2 := by
      by_contra h
      push_neg at h
      have : (1 - z + z^2)^2 < (z * s)^2 := pow_lt_pow_left₀ h (by nlinarith) (by norm_num)
      nlinarith
    nlinarith

theorem OMA.step (z : ℝ) (h0 : 0 < z) (h1 : z ≤ 1) :
    ((1 - z * (1 - z + Real.sqrt (1 + (1 - z)^2))) / (1 + z * (1 - z + Real.sqrt (1 + (1 - z)^2))))^2
      ≤ (((1 - z) / (1 + z))^2)^2 := by
  obtain ⟨hp, hle⟩ := OMA.bnd z h0 h1
  have hk := OMA.key z h0 h1
  set w := z * (1 - z + Real.sqrt (1 + (1 - z)^2)) with hw
  have hA : 0 ≤ (1 - w) / (1 + w) := div_nonneg (by linarith) (by linarith)
  have hB : (1 - w) / (1 + w) ≤ ((1 - z) / (1 + z))^2 := by
    rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
    have := mul_le_mul_of_nonneg_left hk h0.le
    rw [hw]
    nlinarith
  exact pow_le_pow_left₀ hA hB 2

theorem OMA.inv (κ : ℝ) (hκ : 1 ≤ κ) : ∀ i, 0 < silver κ i ∧ silver κ i ≤ 1 := by
  intro i
  induction i with
  | zero =>
    simp only [silver]
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hκ⟩
  | succ n ih =>
    simp only [silver, nextSilver]
    exact OMA.bnd _ ih.1 ih.2

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  intro κ hκ i
  have h := OMA.inv κ hκ i
  simp only [rate, silver, nextSilver]
  exact OMA.step _ h.1 h.2
