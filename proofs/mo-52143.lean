import OMAStatements.S_mo_52143
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c hd₁ hd₂
  have hd : d₁ + d₂ ≠ 0 := by linarith
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    constructor
    · have h := ((((hasDerivAt_pow 2 x).add_const (y ^ 2)).sub_const 1).const_mul c).div_const
        (2 * (d₁ + d₂))
      have heq : c * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) / (2 * (d₁ + d₂)) = c * x / (d₁ + d₂) := by
        rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
          show c * (2 * x) = 2 * (c * x) by ring]
        exact mul_div_mul_left (c * x) (d₁ + d₂) h2
      rwa [heq] at h
    · have h := ((((hasDerivAt_pow 2 y).const_add (x ^ 2)).sub_const 1).const_mul c).div_const
        (2 * (d₁ + d₂))
      have heq : c * (((2 : ℕ) : ℝ) * y ^ (2 - 1)) / (2 * (d₁ + d₂)) = c * y / (d₁ + d₂) := by
        rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
          show c * (2 * y) = 2 * (c * y) by ring]
        exact mul_div_mul_left (c * y) (d₁ + d₂) h2
      rwa [heq] at h
  · intro x y
    refine ⟨?_, ?_, ?_⟩
    · rw [← add_mul, mul_div_cancel₀ c hd]
    · simpa only [mul_one] using ((hasDerivAt_id' x).const_mul c).div_const (d₁ + d₂)
    · simpa only [mul_one] using ((hasDerivAt_id' y).const_mul c).div_const (d₁ + d₂)
  · intro x y hxy
    dsimp only
    rw [hxy, sub_self, mul_zero, zero_div]
