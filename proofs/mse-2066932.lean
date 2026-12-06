import OMAStatements.S_mse_2066932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt (Real.sqrt 11) ^ 2 = Real.sqrt 11 := Real.sq_sqrt (by positivity)
  have h11' : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s u v
    have hs2 : s ^ 2 = 2 := h2
    have hs0 : 0 < s := hp
    have hu : u = 2241 - 1584 * s := by
      have hd : (0:ℝ) < (1 + s) ^ 4 := by positivity
      show 9*(1-2*s)^2/(1+s)^4 = 2241 - 1584 * s
      rw [div_eq_iff hd.ne']
      have e3 : s^3 = 2*s := by rw [pow_succ, hs2]
      have e4 : s^4 = 4 := by rw [show s^4 = (s^2)^2 by ring, hs2]; norm_num
      have e5 : s^5 = 4*s := by rw [pow_succ, e4]
      ring_nf
      rw [e3, e4, hs2, e5]
      ring_nf
    have hv : v = 3/4 + 3/8 * s := by
      show 3/(4*s)*(1+s) = 3/4 + 3/8 * s
      field_simp
      nlinarith [hs2]
    constructor
    · rw [hu]; nlinarith [hs2]
    · rw [hv]; nlinarith [hs2]
  · nlinarith
  · nlinarith
  · have : (3*Real.sqrt (Real.sqrt 11)/4)^4 = 81/256 * (Real.sqrt (Real.sqrt 11)^2)^2 := by ring
    rw [this, h11, h11']; norm_num
