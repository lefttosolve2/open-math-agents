import OMAStatements.S_mo_236687
import Mathlib

private lemma quadDer (x y v w : ℝ) : HasDerivAt (fun t : ℝ => ((x+t*v)^2+(y+t*w)^2)/2) (x*v+y*w) 0 := by
  have a := ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
  have b := ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add y
  have h := ((a.pow 2).add (b.pow 2)).div_const 2
  simp at h
  convert h using 1 <;> first | rfl | ring

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨?_, ?_, ?_, quadDer⟩
  · intro x y
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro g z hz h
    exact mul_right_cancel₀ hz (h.trans (one_mul z).symm)
  · exact ⟨-1, by simp, by norm_num, by simp⟩
