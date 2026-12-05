import OMAStatements.S_mo_337663
open OMA.S_mo_337663
namespace OMAAux_S_mo_337663

theorem main_aux :
    (∀ x y : ℝ,
      deriv (fun t : ℝ => -y) x - deriv (fun t : ℝ => -x) y = 0 ∧
      -(deriv (fun t : ℝ => -t) x + deriv (fun t : ℝ => -t) y) = 2) ∧
    (∀ x y u v : ℝ, x^2 + y^2 = 1 → x*u + y*v = 0 →
      (-x)*u + (-y)*v = 0) ∧
    ((-1 : ℝ) * 1 + (-0 : ℝ) * 0 = -1)  := by
  refine ⟨fun x y => ?_, fun x y u v _ h => by linarith, by norm_num⟩
  have h1 : ∀ z c : ℝ, deriv (fun _ : ℝ => c) z = 0 := fun z c => deriv_const z c
  have h2 : ∀ z : ℝ, deriv (fun t : ℝ => -t) z = -1 := fun z => (hasDerivAt_neg z).deriv
  rw [h1, h1, h2, h2]
  norm_num
end OMAAux_S_mo_337663

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by exact @OMAAux_S_mo_337663.main_aux
