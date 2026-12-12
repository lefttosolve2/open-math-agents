import OMAStatements.S_arxiv_1907_09056
import Mathlib

theorem OMA.key (K β a₀ a₁ t : ℝ) (hpos : 0 < 1 + a₁ * t)
    (h : K - β * t = a₀ / Real.sqrt (1 + a₁ * t)) :
    (K - β * t) ^ 2 * (1 + a₁ * t) = a₀ ^ 2 := by
  have hs : 0 < Real.sqrt (1 + a₁ * t) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (1 + a₁ * t) ^ 2 = 1 + a₁ * t := Real.sq_sqrt hpos.le
  have h2 : (K - β * t) * Real.sqrt (1 + a₁ * t) = a₀ := by
    rw [h]; field_simp
  rw [← hsq, ← h2]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09056.main := by
  intro a c₀ c₁ c₂ b ha hc hb ⟨a₀, a₁, ha₀, ha₁, hall⟩
  have hβ : a * c₂ * b ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hc.ne') hb
  have hz : ∀ ζ ∈ Set.Icc (-1 : ℝ) 1,
      (a * (c₀ + c₁ * b) - a * c₂ * b * ζ ^ 2) = a₀ / Real.sqrt (1 + a₁ * ζ ^ 2) := by
    intro ζ hζ; rw [← hall ζ hζ]; ring
  have h0 := hz 0 (by norm_num)
  simp at h0
  set K := a * (c₀ + c₁ * b) with hK
  set β := a * c₂ * b with hβdef
  have e1 := OMA.key K β a₀ a₁ ((1/3:ℝ)^2) (by nlinarith) (hz (1/3) (by norm_num))
  have e2 := OMA.key K β a₀ a₁ ((1/2:ℝ)^2) (by nlinarith) (hz (1/2) (by norm_num))
  have e3 := OMA.key K β a₀ a₁ ((1:ℝ)^2) (by nlinarith) (hz 1 (by norm_num))
  rw [← h0] at e1 e2 e3
  have g1 : (a₁ * K ^ 2 - 2 * K * β) + (1/9) * (β ^ 2 - 2 * K * β * a₁) + (1/9)^2 * (β ^ 2 * a₁) = 0 := by
    linear_combination 9 * e1
  have g2 : (a₁ * K ^ 2 - 2 * K * β) + (1/4) * (β ^ 2 - 2 * K * β * a₁) + (1/4)^2 * (β ^ 2 * a₁) = 0 := by
    linear_combination 4 * e2
  have g3 : (a₁ * K ^ 2 - 2 * K * β) + 1 * (β ^ 2 - 2 * K * β * a₁) + 1^2 * (β ^ 2 * a₁) = 0 := by
    linear_combination e3
  have hC : β ^ 2 * a₁ = 0 := by
    linear_combination (81/10) * g1 - (48/5) * g2 + (3/2) * g3
  have ha1 : a₁ = 0 := by
    rcases mul_eq_zero.mp hC with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) hβ
    · exact h
  subst ha1
  have : β ^ 2 = 0 := by linear_combination (4/3) * (g3 - g2)
  exact hβ (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
