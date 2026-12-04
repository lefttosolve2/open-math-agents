import OMAStatements.S_mo_396623

open OMA.S_mo_396623

namespace OMA.P_mo_396623
end OMA.P_mo_396623

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t h0 hD hinv hx hint
  have key : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun s => φ (x s, t - s)) (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => (x s, t - s)) (f (x s) + g (x s), -1) s :=
      (hx s hs).prodMk ((hasDerivAt_id s).const_sub t)
    have h2 := (hD (x s, t - s)).comp_hasDerivAt s h1
    have e : D (x s, t - s) (f (x s) + g (x s), -1) = D (x s, t - s) (g (x s), 0) := by
      have e1 : ((f (x s) + g (x s), (-1:ℝ)) : E × ℝ) = (f (x s), 0) + (g (x s), 0) - (0, 1) := by
        ext <;> simp
      rw [e1, map_sub, map_add, hinv]; abel
    rw [e] at h2; exact h2
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt key hint
  rw [h3]; simp [h0]
