import OMAStatements.S_mo_203822
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_203822.main := fun E B R σ _ _ => by
  have e : ∀ x : ℝ, (((1/2 : ℝ) * E ((x+B)/(Real.sqrt (2*(R-1))*σ)) +
      (1/2 : ℝ) * E ((x-B)/(Real.sqrt (2*(R-1))*σ)))^((1 : ℕ)-1)) * x = x := fun x => by simp
  simp only [e]
  rw [integral_id]
  have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · intro h1
    have h2 : σ ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [hs, h1]
      norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
    · left
      exact h3
    · right
      rw [h3]
      ring
  · rintro (h1 | h1)
    · rw [h1, hs]
      norm_num
    · rw [h1]
      have h2 : (-Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by ring
      rw [h2, hs]
      norm_num
