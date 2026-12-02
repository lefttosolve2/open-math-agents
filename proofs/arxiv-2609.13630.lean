import OMAStatements.S_arxiv_2609_13630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13630.main := by
  intro D₁ D₂ D₃ a b u₁ u₂ u₃ r μ ν hu₁ hu₂ hu₃ hr hμ hν ha hb hN e1 e2 e3 h₁ h₂ h₃ hh₁ hh₂ hh₃ hA hB
  simp only [OMA.S_arxiv_2609_13630.gainNumerator, OMA.S_arxiv_2609_13630.gainDenominator] at hN ⊢
  have key : h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3)
      - r * (16 + 432 * (h₁ + h₂ + h₃))
      = -8 * ((h₁ - u₁)^2 * (h₁ + 2*u₁) + (h₂ - u₂)^2 * (h₂ + 2*u₂) + (h₃ - u₃)^2 * (h₃ + 2*u₃))
        + μ * (h₁ + h₂ - a) + ν * (h₂ + h₃ - b) := by
    linear_combination (h₁ - u₁) * e1 + (h₂ - u₂) * e2 + (h₃ - u₃) * e3 + hN - μ * ha - ν * hb
  have T1 : 0 ≤ (h₁ - u₁)^2 * (h₁ + 2*u₁) := by positivity
  have T2 : 0 ≤ (h₂ - u₂)^2 * (h₂ + 2*u₂) := by positivity
  have T3 : 0 ≤ (h₃ - u₃)^2 * (h₃ + 2*u₃) := by positivity
  have M1 : μ * (h₁ + h₂ - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
  have M2 : ν * (h₂ + h₃ - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν (by linarith)
  have hden : 0 < 16 + 432 * (h₁ + h₂ + h₃) := by positivity
  have hrd : 0 < r * (16 + 432 * (h₁ + h₂ + h₃)) := mul_pos hr hden
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle : h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3)
      ≤ r * (16 + 432 * (h₁ + h₂ + h₃)) := by linarith
  have hmax : max (h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3)) 0
      ≤ r * (16 + 432 * (h₁ + h₂ + h₃)) := max_le hle hrd.le
  have hrw : r / Real.pi = (r * (16 + 432 * (h₁ + h₂ + h₃))) /
      (Real.pi * (16 + 432 * (h₁ + h₂ + h₃))) := by
    field_simp
  have hpd : 0 < Real.pi * (16 + 432 * (h₁ + h₂ + h₃)) := mul_pos hpi hden
  show max (h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3)) 0 /
      (Real.pi * (16 + 432 * (h₁ + h₂ + h₃))) ≤ r / Real.pi ∧
    (max (h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3)) 0 /
      (Real.pi * (16 + 432 * (h₁ + h₂ + h₃))) = r / Real.pi ↔ h₁ = u₁ ∧ h₂ = u₂ ∧ h₃ = u₃)
  rw [hrw]
  refine ⟨div_le_div_of_nonneg_right hmax hpd.le, ?_⟩
  rw [div_left_inj' hpd.ne']
  constructor
  · intro heq
    have hN' : h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3)
        = r * (16 + 432 * (h₁ + h₂ + h₃)) := by
      rcases max_cases (h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3)) 0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at heq; exact heq
      · rw [h1] at heq; linarith
    have z1 : (h₁ - u₁)^2 * (h₁ + 2*u₁) = 0 := by linarith
    have z2 : (h₂ - u₂)^2 * (h₂ + 2*u₂) = 0 := by linarith
    have z3 : (h₃ - u₃)^2 * (h₃ + 2*u₃) = 0 := by linarith
    have sol : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x - y)^2 * (x + 2*y) = 0 → x = y := by
      intro x y hx hy hz
      rcases mul_eq_zero.mp hz with h | h
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        linarith
      · linarith
    exact ⟨sol _ _ hh₁ hu₁ z1, sol _ _ hh₂ hu₂ z2, sol _ _ hh₃ hu₃ z3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hN' : h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3)
        = r * (16 + 432 * (h₁ + h₂ + h₃)) := by
      have : h₁ + h₂ - a = 0 := by linarith
      have : h₂ + h₃ - b = 0 := by linarith
      nlinarith
    rw [hN']
    exact max_eq_left hrd.le
