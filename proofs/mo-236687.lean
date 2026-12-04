import OMAStatements.S_mo_236687
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro g z hz h
    exact mul_right_cancel₀ hz (by rw [h, one_mul])
  · refine ⟨-1, by simp, ?_, by simp⟩
    intro h
    have := congrArg Complex.re h
    norm_num at this
  · intro x y v w
    have hf : (fun t : ℝ => ((x+t*v)^2+(y+t*w)^2)/2)
        = fun t => (x^2+y^2)/2 + (x*v+y*w) * t + ((v^2+w^2)/2) * t^2 := by
      funext t; ring
    rw [hf]
    have h1 : HasDerivAt (fun t : ℝ => (x^2+y^2)/2 + (x*v+y*w) * t) (x*v+y*w) 0 := by
      have := ((hasDerivAt_id' (0:ℝ)).const_mul (x*v+y*w)).const_add ((x^2+y^2)/2)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => ((v^2+w^2)/2) * t^2) 0 0 := by
      have := (hasDerivAt_pow 2 (0:ℝ)).const_mul ((v^2+w^2)/2)
      simpa using this
    have h3 := h1.fun_add h2
    simpa using h3
