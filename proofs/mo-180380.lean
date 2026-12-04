import OMAStatements.S_mo_180380

namespace OMA.P_mo_180380

open OMA.S_mo_180380

theorem solution : ∀ a T o : ℝ,
    (∀ ε t : ℝ,
      HasDerivAt (fun s : ℝ => Real.exp (a*s + ε*(T*s^2/2 - s^3/3)))
        ((a + ε*t*(T-t)) * Real.exp (a*t + ε*(T*t^2/2 - t^3/3))) t) ∧
    (∀ ε : ℝ, Real.exp (a*0 + ε*(T*0^2/2 - 0^3/3)) = 1) ∧
    (0*(T-0) = 0 ∧ T*(T-T) = 0) ∧
    HasDerivAt (fun ε : ℝ => o * Real.exp (a*T + ε*(T*T^2/2 - T^3/3)))
      (o * Real.exp (a*T) * T^3/6) 0 := by
  intro a T o
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε t
    have h_lin : HasDerivAt (fun s : ℝ => a * s) (a * 1) t :=
      (hasDerivAt_id t).const_mul a
    have h_sq : HasDerivAt (fun s : ℝ => T * s ^ 2 / 2) (T * (2 * t ^ 1) / 2) t :=
      ((hasDerivAt_pow 2 t).const_mul T).div_const 2
    have h_cu : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (3 * t ^ 2 / 3) t :=
      (hasDerivAt_pow 3 t).div_const 3
    have h_exp : HasDerivAt (fun s : ℝ => a * s + ε * (T * s ^ 2 / 2 - s ^ 3 / 3))
        (a + ε * t * (T - t)) t := by
      have hsub := (h_sq.sub h_cu).const_mul ε
      exact (h_lin.add hsub).congr_deriv (by ring)
    exact (h_exp.exp).congr_deriv (by ring)
  · intro ε
    simp
  · constructor <;> ring
  · have h_lin : HasDerivAt (fun ε : ℝ => a * T + ε * (T * T ^ 2 / 2 - T ^ 3 / 3))
        (T * T ^ 2 / 2 - T ^ 3 / 3) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (T * T ^ 2 / 2 - T ^ 3 / 3)).const_add (a * T)
      exact h1.congr_deriv (by ring)
    exact ((h_lin.exp).const_mul o).congr_deriv (by simp; ring)

end OMA.P_mo_180380

theorem OMA.solution : type_of% @OMA.S_mo_180380.main := OMA.P_mo_180380.solution
