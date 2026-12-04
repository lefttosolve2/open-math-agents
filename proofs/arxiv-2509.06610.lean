import OMAStatements.S_arxiv_2509_06610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hev hsum hne hp hμ hτ
  simp only [Fin.sum_univ_three] at *
  have h0 := hev 0
  have h1 := hev 1
  have h2 := hev 2
  have key : ∀ e : ℝ, 0 < e → (1 / e - 1) ^ 2 * e = (1 / e - 1) - (1 - e) := by
    intro e he; field_simp
  rw [key _ h0, key _ h1, key _ h2]
  have hS : 0 < (1 / ev 0 - 1) + (1 / ev 1 - 1) + (1 / ev 2 - 1) := by
    have k2 : ∀ e : ℝ, 0 < e → 1 / e - 1 = (1 - e) ^ 2 / e + (1 - e) := by
      intro e he; field_simp; ring
    rw [k2 _ h0, k2 _ h1, k2 _ h2]
    have a0 : 0 ≤ (1 - ev 0) ^ 2 / ev 0 := by positivity
    have a1 : 0 ≤ (1 - ev 1) ^ 2 / ev 1 := by positivity
    have a2 : 0 ≤ (1 - ev 2) ^ 2 / ev 2 := by positivity
    obtain ⟨i, hi⟩ := hne
    have hpos : 0 < (1 - ev i) ^ 2 / ev i := by
      have : (1 - ev i) ^ 2 > 0 := by
        have : 1 - ev i ≠ 0 := fun h => hi (by linarith)
        positivity
      exact div_pos this (hev i)
    fin_cases i <;> simp at hpos <;> linarith
  set S := (1 / ev 0 - 1) + (1 / ev 1 - 1) + (1 / ev 2 - 1) with hSdef
  have hS2 : (1 / ev 0 - 1 - (1 - ev 0)) + (1 / ev 1 - 1 - (1 - ev 1)) +
      (1 / ev 2 - 1 - (1 - ev 2)) = S := by rw [hSdef]; linarith
  rw [hS2]
  constructor
  · intro h
    have h' : p / (2 * μ) = 1 / τ := by
      have := mul_right_cancel₀ hS.ne' (by linarith : (-(p / (2 * μ))) * S = (-(1 / τ)) * S)
      linarith
    field_simp at h'
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
