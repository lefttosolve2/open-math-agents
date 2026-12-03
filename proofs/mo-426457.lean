import OMAStatements.S_mo_426457

namespace OMA.P_mo_426457

open OMA.S_mo_426457

theorem solution : ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) ∧
      (∀ x y, deriv (deriv (fun t => u t y)) x +
        deriv (deriv (fun t => u x t)) y = 0) ∧
      ∃ p q : ℝ × ℝ,
        p.1 ^ 2 + p.2 ^ 2 < 1 ∧ q.1 ^ 2 + q.2 ^ 2 < 1 ∧
        (1 : ℝ) / 8 ≤ u p.1 p.2 ∧ (1 : ℝ) / 8 ≤ u q.1 q.2 ∧
        ¬ (1 : ℝ) / 8 ≤ u ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) := by
  refine ⟨fun x y => x ^ 2 - y ^ 2, ?_, ?_, ?_⟩
  · fun_prop
  · intro x y
    have hx1 : deriv (fun t : ℝ => t ^ 2 - y ^ 2) = fun t : ℝ => 2 * t := by
      ext t
      have h : HasDerivAt (fun t : ℝ => t ^ 2 - y ^ 2) (2 * t) t :=
        ((hasDerivAt_pow 2 t).sub_const (y ^ 2)).congr_deriv (by simp)
      exact h.deriv
    have hy1 : deriv (fun t : ℝ => x ^ 2 - t ^ 2) = fun t : ℝ => -2 * t := by
      ext t
      have h : HasDerivAt (fun t : ℝ => x ^ 2 - t ^ 2) (-2 * t) t :=
        ((hasDerivAt_pow 2 t).const_sub (x ^ 2)).congr_deriv (by simp)
      exact h.deriv
    rw [hx1, hy1]
    have hx2 : deriv (fun t : ℝ => 2 * t) x = 2 :=
      (((hasDerivAt_id' x).const_mul (2 : ℝ)).congr_deriv (by ring)).deriv
    have hy2 : deriv (fun t : ℝ => -2 * t) y = -2 :=
      (((hasDerivAt_id' y).const_mul (-2 : ℝ)).congr_deriv (by ring)).deriv
    rw [hx2, hy2]
    ring
  · refine ⟨(1 / 2, 0), (-1 / 2, 0), ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end OMA.P_mo_426457

theorem OMA.solution : type_of% @OMA.S_mo_426457.main := OMA.P_mo_426457.solution
