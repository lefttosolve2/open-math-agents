import OMAStatements.S_mo_396623

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t hzero hφ hflow hx hint
  have hd (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      HasDerivAt (fun u => φ (x u, t - u)) (D (x s, t - s) (g (x s), 0)) s := by
    have ht : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub t
    have h := (hφ (x s, t - s)).comp_hasDerivAt s ((hx s hs).prodMk ht)
    have hp : (f (x s) + g (x s), (-1 : ℝ)) =
        (f (x s), 0) + (g (x s), 0) - (0, 1) := by simp
    have he : D (x s, t - s) (f (x s) + g (x s), (-1 : ℝ)) =
        D (x s, t - s) (g (x s), 0) := by
      rw [hp, map_sub, map_add, hflow, add_sub_cancel_left]
    rw [he] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_self, hzero]
  abel
