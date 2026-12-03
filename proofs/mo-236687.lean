import OMAStatements.S_mo_236687

namespace OMA.P_mo_236687
open OMA.S_mo_236687

theorem solution :
    (∀ x y : ℝ, (x^2+y^2)/2 = 0 ↔ x = 0 ∧ y = 0) ∧
    (∀ g z : ℂ, z ≠ 0 → g*z = z → g = 1) ∧
    (∃ g : ℂ, ‖g‖ = 1 ∧ g ≠ 1 ∧ g*0 = 0) ∧
    (∀ x y v w : ℝ, HasDerivAt (fun t : ℝ => ((x+t*v)^2+(y+t*w)^2)/2)
      (x*v+y*w) 0) := by
  refine ⟨fun x y => ⟨fun h => ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩,
    by rintro ⟨rfl, rfl⟩; norm_num⟩,
    fun g z hz hgz => ?_, ⟨-1, by simp, by norm_num, by simp⟩, fun x y v w => ?_⟩
  · have : (g - 1) * z = 0 := by linear_combination hgz
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hz)
  · have h1 : HasDerivAt (fun t : ℝ => (x + t * v) ^ 2) (2 * x * v) 0 := by
      have ha : HasDerivAt (fun t : ℝ => x + t * v) (0 + 1 * v) 0 :=
        (hasDerivAt_const 0 x).add ((hasDerivAt_id 0).mul_const v)
      exact (ha.pow 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => (y + t * w) ^ 2) (2 * y * w) 0 := by
      have ha : HasDerivAt (fun t : ℝ => y + t * w) (0 + 1 * w) 0 :=
        (hasDerivAt_const 0 y).add ((hasDerivAt_id 0).mul_const w)
      exact (ha.pow 2).congr_deriv (by norm_num)
    exact ((h1.add h2).div_const 2).congr_deriv (by ring)

end OMA.P_mo_236687

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := OMA.P_mo_236687.solution
