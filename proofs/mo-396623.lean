import OMAStatements.S_mo_396623

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t hφ0 hD hinv hx hint
  let h : ℝ → E := fun s => φ (x s, t - s)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt h (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have hsub : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hpair : HasDerivAt (fun u : ℝ => (x u, t - u)) (f (x s) + g (x s), (-1 : ℝ)) s :=
      (hx s hs).prodMk hsub
    have hcomp : HasDerivAt h (D (x s, t - s) (f (x s) + g (x s), (-1 : ℝ))) s :=
      (hD (x s, t - s)).comp_hasDerivAt s hpair
    have hsplit : (f (x s) + g (x s), (-1 : ℝ)) =
        ((f (x s), (0 : ℝ)) - (0, (1 : ℝ))) + (g (x s), (0 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_sub, hinv (x s) (t - s), sub_self, zero_add] at hcomp
    exact hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  dsimp only [h] at hftc
  rw [sub_self, sub_zero, hφ0 (x t)] at hftc
  rw [hftc, add_sub_cancel]
