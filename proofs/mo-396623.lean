import OMAStatements.S_mo_396623

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t hφ0 hφD hD hx hint
  let F : ℝ → E := fun s => φ (x s, t - s)
  have hF : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have hts : HasDerivAt (fun s => t - s) (-1 : ℝ) s :=
      (hasDerivAt_id' s).const_sub t
    have hp : HasDerivAt (fun s => (x s, t - s)) (f (x s) + g (x s), -1) s :=
      (hx s hs).prodMk hts
    have hcomp : HasDerivAt F (D (x s, t - s) (f (x s) + g (x s), -1)) s :=
      (hφD (x s, t - s)).comp_hasDerivAt s hp
    have hlin : D (x s, t - s) (f (x s) + g (x s), -1) = D (x s, t - s) (g (x s), 0) := by
      have hsplit :
          (f (x s) + g (x s), (-1 : ℝ)) = (f (x s), (0 : ℝ)) - (0, 1) + (g (x s), 0) := by
        ext <;> simp
      rw [hsplit, map_add, map_sub, hD (x s) (t - s), sub_self, zero_add]
    rwa [hlin] at hcomp
  have hFTC : ∫ s in 0..t, D (x s, t - s) (g (x s), 0) = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [hFTC]
  simp [F, hφ0]
