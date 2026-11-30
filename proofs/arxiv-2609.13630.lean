import OMAStatements.S_arxiv_2609_13630

open OMA.S_arxiv_2609_13630

private theorem remainder_nonneg {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    0 ≤ (h-u)^2 * (h+2*u) :=
  mul_nonneg (sq_nonneg _) (by linarith)

private theorem remainder_pos {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) (hne : h ≠ u) :
    0 < (h-u)^2 * (h+2*u) := by
  refine mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) ?_
  by_contra! he
  apply hne
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13630.main := by
  intro D₁ D₂ D₃ a b u₁ u₂ u₃ r μ ν hu₁ hu₂ hu₃ hr hμ hν ha hb hz hg₁ hg₂ hg₃
  intro h₁ h₂ h₃ hh₁ hh₂ hh₃ hha hhb
  let F := gainNumerator D₁ D₂ D₃
  let L := gainDenominator
  change F u₁ u₂ u₃ = r * L u₁ u₂ u₃ at hz
  change max (F h₁ h₂ h₃) 0 / (Real.pi * L h₁ h₂ h₃) ≤ r / Real.pi ∧
    (max (F h₁ h₂ h₃) 0 / (Real.pi * L h₁ h₂ h₃) = r / Real.pi ↔
      h₁ = u₁ ∧ h₂ = u₂ ∧ h₃ = u₃)
  have identity :
      F h₁ h₂ h₃ - r * L h₁ h₂ h₃ =
        μ * (h₁ + h₂ - a) + ν * (h₂ + h₃ - b) -
          8 * ((h₁-u₁)^2*(h₁+2*u₁) + (h₂-u₂)^2*(h₂+2*u₂) + (h₃-u₃)^2*(h₃+2*u₃)) := by
    have ea : D₁ = μ + 24*u₁^2 + 432*r := by linarith
    have eb : D₂ = μ + ν + 24*u₂^2 + 432*r := by linarith
    have ec : D₃ = ν + 24*u₃^2 + 432*r := by linarith
    calc
      _ = F h₁ h₂ h₃ - r * L h₁ h₂ h₃ -
          (F u₁ u₂ u₃ - r * L u₁ u₂ u₃) := by rw [hz, sub_self, sub_zero]
      _ = _ := by dsimp [F, L, gainNumerator, gainDenominator]; rw [ea, eb, ec, ← ha, ← hb]; ring
  have hL : 0 < L h₁ h₂ h₃ := by dsimp [L, gainDenominator]; linarith
  have lr : 0 < r * L h₁ h₂ h₃ := mul_pos hr hL
  have hπ := Real.pi_pos
  have slope₁ := mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hha)
  have slope₂ := mul_nonpos_of_nonneg_of_nonpos hν (sub_nonpos.mpr hhb)
  have rem₁ := remainder_nonneg hh₁ hu₁
  have rem₂ := remainder_nonneg hh₂ hu₂
  have rem₃ := remainder_nonneg hh₃ hu₃
  have threshold : (r / Real.pi) * (Real.pi * L h₁ h₂ h₃) = r * L h₁ h₂ h₃ := by
    rw [← mul_assoc, div_mul_cancel₀ _ hπ.ne']
  refine ⟨(div_le_iff₀ (mul_pos hπ hL)).mpr ?_, ?_⟩
  · rw [threshold]
    exact max_le (by linarith) lr.le
  · constructor
    · intro he
      have hmax := (div_eq_iff (mul_pos hπ hL).ne').mp he
      rw [threshold] at hmax
      have hf : F h₁ h₂ h₃ = r * L h₁ h₂ h₃ := by
        rcases le_total (F h₁ h₂ h₃) 0 with h | h
        · rw [max_eq_right h] at hmax
          linarith
        · rwa [max_eq_left h] at hmax
      refine ⟨?_, ?_, ?_⟩
      · by_contra hn
        have := remainder_pos hh₁ hu₁ hn
        linarith
      · by_contra hn
        have := remainder_pos hh₂ hu₂ hn
        linarith
      · by_contra hn
        have := remainder_pos hh₃ hu₃ hn
        linarith
    · rintro ⟨rfl, rfl, rfl⟩
      apply (div_eq_iff (mul_pos hπ hL).ne').mpr
      rw [threshold, hz, max_eq_left lr.le]
