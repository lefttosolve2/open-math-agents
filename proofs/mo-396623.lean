import OMAStatements.S_mo_396623

/-!
Proof of `OMA.S_mo_396623.main`:
Differentiating `u(s) = φ (x s, t - s)` for `s ∈ Set.uIcc 0 t` via the chain rule gives
`u'(s) = D (x s, t - s) (f (x s) + g (x s), -1)`.
By linearity of `D (x s, t - s)` and the flow-invariance identity
`D (y, r) (0, 1) = D (y, r) (f y, 0)`, the `(f (x s), 0)` and `(0, -1)` contributions cancel,
leaving `u'(s) = D (x s, t - s) (g (x s), 0)`.
Applying the Fundamental Theorem of Calculus on `[0, t]` yields
`∫ s in 0..t, D (x s, t - s) (g (x s), 0) = φ (x t, 0) - φ (x 0, t) = x t - φ (x 0, t)`.
-/

namespace OMA.Proof_mo_396623

open MeasureTheory

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f g : E → E) (φ : E × ℝ → E) (D : E × ℝ → (E × ℝ →L[ℝ] E))
      (x : ℝ → E) (t : ℝ),
      (∀ y, φ (y, 0) = y) →
      (∀ p, HasFDerivAt φ (D p) p) →
      (∀ y s, D (y, s) (0, 1) = D (y, s) (f y, 0)) →
      (∀ s ∈ Set.uIcc 0 t, HasDerivAt x (f (x s) + g (x s)) s) →
      IntervalIntegrable (fun s => D (x s, t - s) (g (x s), 0)) volume 0 t →
      x t = φ (x 0, t) + ∫ s in 0..t, D (x s, t - s) (g (x s), 0) := by
  intro E _ _ _ f g φ D x t hφ0 hφD hD hx hint
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun r => φ (x r, t - r)) (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have hp : HasDerivAt (fun r => (x r, t - r)) (f (x s) + g (x s), -1) s := by
      have ht : HasDerivAt (fun r : ℝ => t - r) (0 - 1) s :=
        (hasDerivAt_const s t).sub (hasDerivAt_id' s)
      rw [zero_sub] at ht
      exact (hx s hs).prodMk ht
    have hcomp := (hφD (x s, t - s)).comp_hasDerivAt s hp
    have hvec : (f (x s) + g (x s), (-1 : ℝ)) =
        (g (x s), 0) + ((f (x s), 0) - (0, 1)) := by
      ext <;> simp [add_comm]
    have hval : D (x s, t - s) (f (x s) + g (x s), -1) = D (x s, t - s) (g (x s), 0) := by
      rw [hvec, map_add, map_sub, hD (x s) (t - s), sub_self, add_zero]
    rwa [hval] at hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [sub_self, sub_zero, hφ0] at hftc
  rw [hftc]
  abel

end OMA.Proof_mo_396623

theorem OMA.solution : type_of% @OMA.S_mo_396623.main := OMA.Proof_mo_396623.main
