import OMAStatements.S_arxiv_2509_06610
import Mathlib

/-!
Write `S₁ = Σ (1/eᵢ - 1)` and `S₂ = Σ (1/eᵢ - 1)² eᵢ`. Since `(1/e - 1)² e = 1/e - 2 + e` and
`Σ eᵢ = 3`, we get `S₂ = Σ 1/eᵢ - 3 = S₁`. Moreover `S₁ = Σ (1 - eᵢ)²/eᵢ > 0` because some
`eᵢ ≠ 1`. So the equation reads `(p/(2μ)) S₁ = (1/τ) S₁`, i.e. `p/(2μ) = 1/τ`, i.e. `τ = 2μ/p`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hpos hsum hne hp hμ hτ
  simp only [Fin.sum_univ_three] at hsum ⊢
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
  -- Each term `(1/e - 1)² e` equals `1/e - 2 + e`.
  have key : ∀ e : ℝ, 0 < e → (1 / e - 1) ^ 2 * e = 1 / e - 2 + e := by
    intro e he; field_simp; ring
  rw [key _ h0, key _ h1, key _ h2]
  -- `S₁ = Σ (1 - eᵢ)² / eᵢ`, which is positive.
  set S := (1 / ev 0 - 1) + (1 / ev 1 - 1) + (1 / ev 2 - 1) with hS
  have hSq : S = (1 - ev 0) ^ 2 / ev 0 + (1 - ev 1) ^ 2 / ev 1 + (1 - ev 2) ^ 2 / ev 2 := by
    have q : ∀ e : ℝ, 0 < e → (1 - e) ^ 2 / e = (1 / e - 1) + (e - 1) := by
      intro e he; field_simp; ring
    rw [hS, q _ h0, q _ h1, q _ h2]; linarith
  have hSpos : 0 < S := by
    rw [hSq]
    obtain ⟨i, hi⟩ := hne
    have t : ∀ e : ℝ, 0 < e → 0 ≤ (1 - e) ^ 2 / e := fun e he => by positivity
    have t' : ∀ e : ℝ, 0 < e → e ≠ 1 → 0 < (1 - e) ^ 2 / e := fun e he h1 => by
      have : (1 - e) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      positivity
    fin_cases i
    · linarith [t' _ h0 hi, t _ h1, t _ h2]
    · linarith [t _ h0, t' _ h1 hi, t _ h2]
    · linarith [t _ h0, t _ h1, t' _ h2 hi]
  have hS2 : 1 / ev 0 - 2 + ev 0 + (1 / ev 1 - 2 + ev 1) + (1 / ev 2 - 2 + ev 2) = S := by
    rw [hS]; linarith
  rw [hS2]
  constructor
  · intro h
    have : p / (2 * μ) = 1 / τ := by
      have := mul_right_cancel₀ hSpos.ne' (by linarith : -(p / (2 * μ)) * S = -(1 / τ) * S)
      linarith
    field_simp at this ⊢; linarith
  · intro h; subst h; field_simp
