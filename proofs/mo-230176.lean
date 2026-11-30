import OMAStatements.S_mo_230176

-- c = f 0 satisfies c = 2c³; y = 0 gives f x = 0 or c (f x + c) = 1, i.e. f x = c when 2c² = 1;
-- f x = 0 would force c = f (x + -x) = 0.

namespace OMA.P230176

theorem sqrt_half : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linarith [show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = Real.sqrt 2 * Real.sqrt 2 / 4 by ring]

end OMA.P230176

open OMA.P230176 in
theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro f
  constructor
  · intro hf
    set c := f 0 with hc
    have h00 : c = c * c * (c + c) := by simpa using hf 0 0
    have hx0 : ∀ x, f x = f x * c * (f x + c) := fun x => by simpa using hf x 0
    by_cases hc0 : c = 0
    · refine ⟨0, Or.inl rfl, fun x => ?_⟩
      have := hx0 x
      rw [hc0] at this
      linarith
    · have hcc : c * c = 1 / 2 := by
        have : c * (2 * (c * c) - 1) = 0 := by linear_combination -h00
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hc0
        · linarith
      have hfx : ∀ x, f x = c := by
        intro x
        have e := hx0 x
        have e2 : f x * (c * (f x + c) - 1) = 0 := by linear_combination -e
        rcases mul_eq_zero.1 e2 with h | h
        · exfalso
          apply hc0
          have := hf x (-x)
          rw [add_neg_cancel, h] at this
          rw [hc]
          linarith
        · have e3 : c * (f x - c) = 0 := by linear_combination h - 2 * hcc
          rcases mul_eq_zero.1 e3 with h' | h'
          · exact absurd h' hc0
          · linarith
      refine ⟨c, ?_, hfx⟩
      right
      have : c * c = (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) := by rw [hcc, sqrt_half]
      exact mul_self_eq_mul_self_iff.1 this
  · rintro ⟨c, hc, hfc⟩ x y
    simp only [hfc]
    rcases hc with rfl | rfl | rfl
    · ring
    · linear_combination (-(Real.sqrt 2 / 2) * 2) * sqrt_half
    · linear_combination ((Real.sqrt 2 / 2) * 2) * sqrt_half
