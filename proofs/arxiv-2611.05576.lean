import OMAStatements.S_arxiv_2611_05576
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05576.main := by
  intro p r hp hr A B Δ lower upper
  have hA : 0 < A := by show 0 < 4 * p + 2 * p ^ 2; positivity
  have hΔ : Δ = 9 * p ^ 2 + 4 * p ^ 3 := by
    show (4 * p + 2 * p ^ 2) ^ 2 / 4 + (4 * p + 2 * p ^ 2) * p - (p ^ 4 + 2 * p ^ 3 - p ^ 2) = _
    ring
  have hs0 : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
  have hs : Real.sqrt Δ ^ 2 = 9 * p ^ 2 + 4 * p ^ 3 := by
    rw [Real.sq_sqrt (by rw [hΔ]; positivity), hΔ]
  have hAh : A / 2 = 2 * p + p ^ 2 := by show (4 * p + 2 * p ^ 2) / 2 = _; ring
  have hB : B = p ^ 4 + 2 * p ^ 3 - p ^ 2 := rfl
  have hAe : A = 4 * p + 2 * p ^ 2 := rfl
  have hlow : lower = p + (2 * p + p ^ 2) - Real.sqrt Δ := by
    show p + A / 2 - Real.sqrt Δ = _; rw [hAh]
  have hup : upper = p + (2 * p + p ^ 2) + Real.sqrt Δ := by
    show p + A / 2 + Real.sqrt Δ = _; rw [hAh]
  have key : ∀ r : ℝ, (r - p) ^ 2 - (A * r - B) = (r - lower) * (r - upper) := by
    intro r; rw [hlow, hup, hAe, hB]; linear_combination hs
  have hlu : lower ≤ upper := by rw [hlow, hup]; linarith
  have hup_p : p ≤ upper := by rw [hup]; nlinarith
  have hlowp : lower ≤ p ↔ p ^ 2 ≤ 5 := by
    rw [hlow]
    constructor
    · intro h
      have h1 : 2 * p + p ^ 2 ≤ Real.sqrt Δ := by linarith
      have h2 : (2 * p + p ^ 2) ^ 2 ≤ Real.sqrt Δ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [hs] at h2
      nlinarith
    · intro h
      have h2 : (2 * p + p ^ 2) ^ 2 ≤ Real.sqrt Δ ^ 2 := by rw [hs]; nlinarith
      nlinarith
  have hsqrt : ∀ r : ℝ, 0 ≤ A * r - B →
      (r - p ≤ Real.sqrt (A * r - B) ↔ r ≤ p ∨ (r - p) ^ 2 ≤ A * r - B) := by
    intro r h
    constructor
    · intro h1
      by_cases hrp : r ≤ p
      · exact Or.inl hrp
      · push Not at hrp
        right
        have := pow_le_pow_left₀ (by linarith) h1 2
        rwa [Real.sq_sqrt h] at this
    · rintro (h1 | h1)
      · linarith [Real.sqrt_nonneg (A * r - B)]
      · exact le_trans (le_abs_self _) (Real.abs_le_sqrt h1)
  split_ifs with h5
  · rw [Real.lt_sqrt hp.le] at h5
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(div_le_iff₀ hA).2 (by linarith), ?_⟩
      rcases (hsqrt r h1).1 h2 with h | h
      · linarith
      · have := key r
        by_contra hc
        push Not at hc
        nlinarith
    · rintro ⟨h1, h2⟩
      have hAr : 0 ≤ A * r - B := by rw [div_le_iff₀ hA] at h1; linarith
      refine ⟨hAr, (hsqrt r hAr).2 ?_⟩
      by_cases hrp : r ≤ p
      · exact Or.inl hrp
      · right
        push Not at hrp
        have hl : lower ≤ p := hlowp.2 h5.le
        have := key r
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ r - lower by linarith) (show (0 : ℝ) ≤ upper - r by linarith)]
  · rw [Real.lt_sqrt hp.le] at h5
    push Not at h5
    constructor
    · rintro ⟨h1, h2⟩
      rcases (hsqrt r h1).1 h2 with h | h
      · have hBp : A * p ≤ B := by rw [hAe, hB]; nlinarith
        have hr' : p ≤ r := by
          by_contra hc; push Not at hc
          nlinarith
        have hrp : r = p := le_antisymm h hr'
        subst hrp
        have h55 : r ^ 2 ≤ 5 := by
          have : B ≤ A * r := by linarith
          rw [hAe, hB] at this
          nlinarith
        exact ⟨hlowp.2 h55, hup_p⟩
      · have := key r
        constructor
        · by_contra hc; push Not at hc; nlinarith
        · by_contra hc; push Not at hc; nlinarith
    · rintro ⟨h1, h2⟩
      have := key r
      have hq : (r - p) ^ 2 ≤ A * r - B := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ r - lower by linarith) (show (0 : ℝ) ≤ upper - r by linarith)]
      have hAr : 0 ≤ A * r - B := by nlinarith [sq_nonneg (r - p)]
      exact ⟨hAr, (hsqrt r hAr).2 (Or.inr hq)⟩
