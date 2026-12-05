import OMAStatements.S_mo_220359

namespace OMA.P_mo_220359

/-- Coordinate equivalence between `GL⁺(2, ℝ)` columns `(u, v)` and `ℂˣ × ℍ` pairs `(u, τ)`
via `τ = v / u` and `v = u * τ`. -/
theorem solution_main : type_of% @OMA.S_mo_220359.main := by
  constructor
  · intro u v hdet
    have hu : u ≠ 0 := by
      intro h0
      subst h0
      simp at hdet
    have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨hu, ?_, mul_div_cancel₀ v hu⟩
    rw [Complex.div_im, ← sub_div]
    exact div_pos (by linarith) hns
  · intro u τ hu hτ
    have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨?_, mul_div_cancel_left₀ τ hu⟩
    rw [Complex.mul_im, Complex.mul_re]
    have hns_eq : Complex.normSq u = u.re * u.re + u.im * u.im := rfl
    nlinarith

end OMA.P_mo_220359

theorem OMA.solution : type_of% @OMA.S_mo_220359.main :=
  OMA.P_mo_220359.solution_main
