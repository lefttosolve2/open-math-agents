import OMAStatements.S_mo_402483
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_402483.main := fun f g x b hfx hf hg => by
  have hne : f x ≠ 0 := hfx.ne'
  refine ⟨hf.inv hne, ?_, ?_⟩
  · have e : ∀ u v w : ℝ, u ≠ 0 →
        ((-w) * u ^ 2 - (-v) * (((2:ℕ):ℝ) * u ^ (2 - 1) * v)) / (u ^ 2) ^ 2
          = (2 * v ^ 2 - u * w) / u ^ 3 := by
      intro u v w hu
      rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hu)) (pow_ne_zero 3 hu)]
      have e1 : (2 - 1 : ℕ) = 1 := rfl
      rw [e1, pow_one]
      push_cast
      ring
    have h2 : HasDerivAt (fun t => (f t)^2) (((2:ℕ):ℝ) * f x ^ (2 - 1) * g x) x := hf.pow 2
    have h3 : HasDerivAt (fun t => -(g t)/(f t)^2)
        (((-b) * (f x) ^ 2 - (-(g x)) * (((2:ℕ):ℝ) * f x ^ (2 - 1) * g x)) / ((f x) ^ 2) ^ 2) x :=
      (hg.neg).div h2 (pow_ne_zero 2 hne)
    exact h3.congr_deriv (e (f x) (g x) b hne)
  · rw [le_div_iff₀ (pow_pos hfx 3), zero_mul, sub_nonneg]
