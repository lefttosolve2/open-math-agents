import OMAStatements.S_mo_236687
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro g z hz h
    have : (g - 1) * z = 0 := by rw [sub_mul, h, one_mul, sub_self]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact sub_eq_zero.mp h1
    · exact absurd h1 hz
  · refine ⟨-1, by simp, by norm_num, by simp⟩
  · intro x y v w
    have h1 : HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ => y + t * w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const w).const_add y
    have h : HasDerivAt (fun t : ℝ => ((x+t*v)^2+(y+t*w)^2)/2)
        ((((2:ℕ):ℝ)*(x+0*v)^(2-1)*v + ((2:ℕ):ℝ)*(y+0*w)^(2-1)*w)/2) 0 :=
      ((h1.pow 2).add (h2.pow 2)).div_const 2
    convert h using 1
    norm_num
    ring
