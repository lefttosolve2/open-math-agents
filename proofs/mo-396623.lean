import OMAStatements.S_mo_396623

namespace OMA.P_mo_396623

open OMA.S_mo_396623 MeasureTheory

theorem solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t hφ0 hD hInv hx hInt
  let h : ℝ → E := fun s => φ (x s, t - s)
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt h (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have hpair : HasDerivAt (fun r : ℝ => (x r, t - r)) (f (x s) + g (x s), -1) s :=
      (hx s hs).prodMk ((hasDerivAt_const s t).sub (hasDerivAt_id s) |>.congr_deriv (by ring))
    have hcomp := (hD (x s, t - s)).comp_hasDerivAt s hpair
    refine hcomp.congr_deriv ?_
    have hsplit : (f (x s) + g (x s), (-1 : ℝ)) =
        (f (x s), 0) + (g (x s), 0) - (0, 1) := by
      ext <;> simp
    rw [hsplit, map_sub, map_add, hInv (x s) (t - s)]
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt
  dsimp only [h] at hftc
  rw [sub_self, sub_zero, hφ0] at hftc
  rw [hftc]
  abel

end OMA.P_mo_396623

theorem OMA.solution : type_of% @OMA.S_mo_396623.main :=
  OMA.P_mo_396623.solution
