import OMAStatements.S_mo_191179

namespace OMA.P_mo_191179

open OMA.S_mo_191179

theorem solution : ∀ A B C : ℝ, A ≠ 0 →
  Continuous (fun z : ℝ × ℝ => u A C z.1 z.2) ∧
  (∀ x y, HasDerivAt (fun t => u A C t y) (2*C*x) x ∧
           HasDerivAt (fun t => u A C x t) (-2*A*y) y) ∧
  (∀ x y, HasDerivAt (fun t : ℝ => 2*C*t) (2*C) x ∧
           HasDerivAt (fun _ : ℝ => (2*C*x)) 0 y ∧
           HasDerivAt (fun t : ℝ => -2*A*t) (-2*A) y) ∧
  A*(2*C)+2*B*0+C*(-2*A)=0 ∧
  u A C 0 0 + u A C 0 2 ≠ 2*u A C 0 1 := by
  intro A B C hA
  refine ⟨?_, ?_, ?_, by ring, ?_⟩
  · unfold u; fun_prop
  · intro x y
    unfold u
    constructor
    · exact (((hasDerivAt_pow 2 x).const_mul C).sub_const (A * y ^ 2)).congr_deriv (by ring)
    · exact (((hasDerivAt_pow 2 y).const_mul A).const_sub (C * x ^ 2)).congr_deriv (by ring)
  · intro x y
    refine ⟨?_, hasDerivAt_const y (2 * C * x), ?_⟩
    · exact ((hasDerivAt_id x).const_mul (2 * C)).congr_deriv (by ring)
    · exact ((hasDerivAt_id y).const_mul (-2 * A)).congr_deriv (by ring)
  · unfold u
    intro h
    apply hA
    linarith

end OMA.P_mo_191179

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := OMA.P_mo_191179.solution
