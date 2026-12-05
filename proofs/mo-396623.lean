import OMAStatements.S_mo_396623
open OMA.S_mo_396623
open MeasureTheory
namespace OMAAux_S_mo_396623

theorem main_aux :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f g : E → E) (φ : E × ℝ → E) (D : E × ℝ → (E × ℝ →L[ℝ] E))
      (x : ℝ → E) (t : ℝ),
      (∀ y, φ (y, 0) = y) →
      (∀ p, HasFDerivAt φ (D p) p) →
      (∀ y s, D (y, s) (0, 1) = D (y, s) (f y, 0)) →
      (∀ s ∈ Set.uIcc 0 t, HasDerivAt x (f (x s) + g (x s)) s) →
      IntervalIntegrable (fun s => D (x s, t - s) (g (x s), 0)) volume 0 t →
      x t = φ (x 0, t) + ∫ s in 0..t, D (x s, t - s) (g (x s), 0)  := by
  intro E _ _ _ f g φ D x t h0 hD hinv hx hint
  have key : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s => φ (x s, t - s)) (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => (x s, t - s)) (f (x s) + g (x s), (-1:ℝ)) s :=
      (hx s hs).prodMk ((hasDerivAt_id s).const_sub t)
    have h2 := (hD (x s, t - s)).comp_hasDerivAt s h1
    have h3 : D (x s, t - s) (f (x s) + g (x s), -1) = D (x s, t - s) (g (x s), 0) := by
      have e : ((f (x s) + g (x s), -1) : E × ℝ) = (f (x s), 0) + (g (x s), 0) - (0, 1) := by
        simp [Prod.ext_iff]
      rw [e, map_sub, map_add, hinv, add_sub_cancel_left]
    rw [h3] at h2
    exact h2
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt key hint
  rw [h4]
  simp [h0]
end OMAAux_S_mo_396623

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by exact @OMAAux_S_mo_396623.main_aux
