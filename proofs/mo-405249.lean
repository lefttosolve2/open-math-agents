import OMAStatements.S_mo_405249

namespace OMA.P_mo_405249
open OMA.S_mo_405249

theorem solution : ∀ (c t x : ℝ),
    HasDerivAt (fun s : ℝ => (x - c * s)^2) (-2*c*(x-c*t)) t ∧
    HasDerivAt (fun y : ℝ => (y - c * t)^2) (2*(x-c*t)) x ∧
    (-2*c*(x-c*t)) + c*(2*(x-c*t)) = 0 ∧ (x-c*0)^2 = x^2 := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · have h1 : HasDerivAt (fun s : ℝ => x - c * s) (0 - c * 1) t :=
      (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)
    have h2 := h1.pow 2
    have hval : (2 : ℕ) * (x - c * t) ^ (2 - 1) * (0 - c * 1) = -2 * c * (x - c * t) := by
      norm_num; ring
    rwa [hval] at h2
  · have h1 : HasDerivAt (fun y : ℝ => y - c * t) (1 - 0) x :=
      (hasDerivAt_id x).sub (hasDerivAt_const x (c * t))
    have h2 := h1.pow 2
    have hval : (2 : ℕ) * (x - c * t) ^ (2 - 1) * (1 - 0) = 2 * (x - c * t) := by
      norm_num
    rwa [hval] at h2

end OMA.P_mo_405249

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := OMA.P_mo_405249.solution
