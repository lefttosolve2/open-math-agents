import OMAStatements.S_mo_461229

open OMA.S_mo_461229

namespace OMA.P_mo_461229

lemma key (k : ℝ) (hk : 0 < k) (s t : ℝ) :
    (∫ r in Set.Iic s, Real.exp (-(k^2)*(t-r)) * Real.exp (-(k^2)*(s-r)))
      = Real.exp (-(k^2)*(t-s)) / (2*k^2) := by
  have hk2 : 0 < 2 * k ^ 2 := by positivity
  have h : (fun r : ℝ => Real.exp (-(k^2)*(t-r)) * Real.exp (-(k^2)*(s-r)))
      = fun r => Real.exp (-(k^2)*(t+s)) * Real.exp ((2*k^2) * r) := by
    funext r
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [h, MeasureTheory.integral_const_mul, integral_exp_mul_Iic hk2, mul_div_assoc', ← Real.exp_add]
  congr 2
  ring

end OMA.P_mo_461229

theorem OMA.solution : type_of% @OMA.S_mo_461229.main := by
  intro k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have := ((hasDerivAt_id t).const_mul (-(k^2))).exp
    simpa [mul_comm] using this
  · intro x
    constructor
    · have := ((hasDerivAt_id' x).const_mul k).cos
      convert this using 1
      ring
    · have := (((hasDerivAt_id' x).const_mul k).sin).const_mul (-k)
      rw [show -(k^2) * Real.cos (k*x) = -k * (Real.cos (k*x) * (k*1)) by ring]
      exact this
  · intro s t _
    exact OMA.P_mo_461229.key k hk s t
  · rw [OMA.P_mo_461229.key k hk 0 (1/k^2)]
    congr 2
    field_simp
    ring
