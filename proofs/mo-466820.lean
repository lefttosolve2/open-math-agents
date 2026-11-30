import OMAStatements.S_mo_466820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466820.main := by
  intro X
  constructor
  · intro h
    refine ⟨1 * X 1, ?_⟩
    have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => s * X s) 0 t := by
      intro t ht
      have h1 := (hasDerivAt_id t).mul (h t ht)
      have h2 : (1 : ℝ) * X t + id t * (-(X t) / t) = 0 := by
        simp only [id]
        field_simp
        ring
      rw [h2] at h1
      exact h1
    have hconst : ∀ t : ℝ, 0 < t → t * X t = 1 * X 1 := by
      intro t ht
      have := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun s : ℝ => s * X s)
        (fun x hx => ((hd x hx).differentiableAt).differentiableWithinAt)
        (fun x hx => by
          rw [fderivWithin_of_isOpen isOpen_Ioi hx]
          have := (hd x hx).hasFDerivAt.fderiv
          rw [this]
          ext
          simp)
        (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr one_pos)
      simpa using this
    intro t ht
    rw [eq_div_iff ht.ne', mul_comm]
    exact hconst t ht
  · rintro ⟨c, hc⟩ t ht
    have he : X =ᶠ[nhds t] fun s => c / s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hc s hs
    have h1 : HasDerivAt (fun s : ℝ => c / s) (-(X t) / t) t := by
      have h2 := (hasDerivAt_inv ht.ne').const_mul c
      have h3 : c * -(t ^ 2)⁻¹ = -(X t) / t := by
        rw [hc t ht]
        field_simp
      rw [h3] at h2
      simpa [div_eq_mul_inv] using h2
    exact h1.congr_of_eventuallyEq he
