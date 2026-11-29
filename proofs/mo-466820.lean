import OMAStatements.S_mo_466820
import Mathlib

/-!
`t ↦ t X(t)` has zero derivative on `(0, ∞)`, hence is constant there; conversely `c / t` has
derivative `-(c / t) / t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466820.main := by
  intro X
  constructor
  · intro h
    refine ⟨X 1, fun t ht => ?_⟩
    have hd : ∀ s : ℝ, 0 < s → HasDerivAt (fun u => u * X u) 0 s := by
      intro s hs
      have hs0 : s ≠ 0 := hs.ne'
      have e : (1 : ℝ) * X s + s * (-(X s) / s) = 0 := by
        rw [one_mul, mul_div_assoc', mul_div_cancel_left₀ _ hs0, add_neg_cancel]
      have := (hasDerivAt_id' s).mul (h s hs)
      rw [e] at this
      exact this
    have hmin : 0 < min t 1 := lt_min ht one_pos
    have hall := constant_of_has_deriv_right_zero (f := fun u => u * X u) (a := min t 1)
      (b := max t 1)
      (fun x hx => (hd x (lt_of_lt_of_le hmin hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (lt_of_lt_of_le hmin hx.1)).hasDerivWithinAt)
    have h1 : t * X t = min t 1 * X (min t 1) := hall t ⟨min_le_left _ _, le_max_left _ _⟩
    have h2 : 1 * X 1 = min t 1 * X (min t 1) := hall 1 ⟨min_le_right _ _, le_max_right _ _⟩
    rw [eq_div_iff ht.ne']
    linarith
  · rintro ⟨c, hc⟩ t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hd : HasDerivAt (fun u : ℝ => c * u⁻¹) (c * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht0).const_mul c
    have e1 : (fun u : ℝ => c / u) = fun u => c * u⁻¹ := by
      funext u
      rw [div_eq_mul_inv]
    have e2 : -(c / t) / t = c * -(t ^ 2)⁻¹ := by
      field_simp
    have hd' : HasDerivAt (fun u : ℝ => c / u) (c * -(t ^ 2)⁻¹) t := by
      rw [e1]
      exact hd
    have hev : X =ᶠ[nhds t] fun u => c / u := by
      filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Set.Ioi (0 : ℝ) from ht)] with u hu
      exact hc u hu
    rw [hc t ht, e2]
    exact hd'.congr_of_eventuallyEq hev
