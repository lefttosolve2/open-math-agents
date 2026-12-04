import OMAStatements.S_mo_337663

namespace OMA.P_mo_337663
open OMA.S_mo_337663

theorem solution :
    (∀ x y : ℝ,
      deriv (fun t : ℝ => -y) x - deriv (fun t : ℝ => -x) y = 0 ∧
      -(deriv (fun t : ℝ => -t) x + deriv (fun t : ℝ => -t) y) = 2) ∧
    (∀ x y u v : ℝ, x^2 + y^2 = 1 → x*u + y*v = 0 →
      (-x)*u + (-y)*v = 0) ∧
    ((-1 : ℝ) * 1 + (-0 : ℝ) * 0 = -1) := by
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y u v _ h => by linarith, by norm_num⟩
  · rw [deriv_const, deriv_const, sub_self]
  · have h1 : deriv (fun t : ℝ => -t) x = -1 := ((hasDerivAt_id x).neg).deriv
    have h2 : deriv (fun t : ℝ => -t) y = -1 := ((hasDerivAt_id y).neg).deriv
    rw [h1, h2]; norm_num

end OMA.P_mo_337663

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := OMA.P_mo_337663.solution
