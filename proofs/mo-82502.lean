import OMAStatements.S_mo_82502
import Mathlib
namespace OMA.S_mo_82502

theorem rad_pos (t : ℝ) : 0 < rad t := Real.sqrt_pos.2 (by positivity)

theorem rad_sq (t : ℝ) : rad t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

theorem t_add_rad_pos (t : ℝ) : 0 < t + rad t := by
  have hR := rad_pos t
  have hs := rad_sq t
  by_contra h
  have h0 := not_lt.mp h
  have h1 : rad t - t > 0 := by linarith
  have h2 : 0 ≤ -(t + rad t) := by linarith
  nlinarith [mul_nonneg h1.le h2]

theorem hd_rad (t : ℝ) : HasDerivAt rad (t / rad t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add 1)
  have := h1.sqrt (by positivity)
  refine this.congr_deriv ?_
  have := rad_pos t
  unfold rad at this ⊢
  field_simp

theorem hd_ash (t : ℝ) : HasDerivAt ash (1 / rad t) t := by
  have := ((hasDerivAt_id t).add (hd_rad t)).log (ne_of_gt (t_add_rad_pos t))
  refine this.congr_deriv ?_
  have h1 := rad_pos t
  have h2 := t_add_rad_pos t
  simp only [Pi.add_apply, id_eq]
  field_simp
  ring

theorem hd_f (t : ℝ) : HasDerivAt f (ash t) t := by
  have := ((hasDerivAt_id t).mul (hd_ash t)).sub (hd_rad t)
  refine this.congr_deriv ?_
  have h1 := rad_pos t
  try simp only [id]
  field_simp
  ring

theorem hd_g (t : ℝ) : HasDerivAt g (rad t) t := by
  have := (((hasDerivAt_id t).mul (hd_rad t)).add (hd_ash t)).div_const 2
  refine this.congr_deriv ?_
  have h1 := rad_pos t
  have h2 := rad_sq t
  try simp only [id]
  field_simp
  nlinarith [h2]

theorem hd_u (b c t : ℝ) : HasDerivAt (fun t : ℝ => b + c * t) c t := by
  simpa using ((hasDerivAt_id t).const_mul c).const_add b

theorem hd_pos (r s c b t : ℝ) (hc : 0 < c) : HasDerivAt (pos r s c b) (vel r s c b t) t := by
  have hf := (hd_f (b + c * t)).comp t (hd_u b c t)
  have hg := (hd_g (b + c * t)).comp t (hd_u b c t)
  have := ((hf.const_mul r).add (hg.const_mul s)).div_const (c ^ 2)
  refine this.congr_deriv ?_
  unfold vel
  field_simp
  try ring

theorem hd_vel (r s c b t : ℝ) (hc : 0 < c) : HasDerivAt (vel r s c b) (acc r s c b t) t := by
  have hf := (hd_ash (b + c * t)).comp t (hd_u b c t)
  have hg := (hd_rad (b + c * t)).comp t (hd_u b c t)
  have := ((hf.const_mul r).add (hg.const_mul s)).div_const c
  refine this.congr_deriv ?_
  have h1 := rad_pos (b + c * t)
  unfold acc
  field_simp
  try ring

end OMA.S_mo_82502

open OMA.S_mo_82502 in
/-- f' = ash and g' = rad give pos' = vel and vel' = acc; uniqueness of solutions follows since a function with zero derivative on [0,T] is constant. -/
theorem OMA.solution : type_of% @OMA.S_mo_82502.main := by
  intro r s c b T x₀ v₀ x₁ v₁ hc hT
  have hv := fun t => hd_vel r s c b t hc
  have hp := fun t => hd_pos r s c b t hc
  constructor
  · rintro ⟨x, v, hx0, hv0, hxT, hvT, hd⟩
    have hw : ∀ t ∈ Set.Icc 0 T, v t = v₀ + vel r s c b t - vel r s c b 0 := by
      have := constant_of_has_deriv_right_zero (f := fun t => v t - vel r s c b t) (a := 0) (b := T)
        (fun t ht => ((hd t ht).2.continuousAt.sub (hv t).continuousAt).continuousWithinAt)
        (fun t ht => by
          have := ((hd t (Set.Ico_subset_Icc_self ht)).2.sub (hv t)).hasDerivWithinAt
            (s := Set.Ici t)
          exact this.congr_deriv (sub_self _))
      intro t ht
      have := this t ht
      rw [hv0] at this
      linarith
    refine ⟨by rw [← hvT, hw T ⟨hT, le_rfl⟩], ?_⟩
    have := constant_of_has_deriv_right_zero
      (f := fun t => x t - (v₀ - vel r s c b 0) * t - pos r s c b t) (a := 0) (b := T)
      (fun t ht => (((hd t ht).1.continuousAt.sub
        ((continuous_const.mul continuous_id).continuousAt)).sub (hp t).continuousAt).continuousWithinAt)
      (fun t ht => by
        have ht' := Set.Ico_subset_Icc_self ht
        have := (((hd t ht').1.sub ((hasDerivAt_id t).const_mul (v₀ - vel r s c b 0))).sub
          (hp t)).hasDerivWithinAt (s := Set.Ici t)
        refine this.congr_deriv ?_
        rw [hw t ht']; simp)
    have := this T ⟨hT, le_rfl⟩
    rw [hx0, hxT] at this
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => x₀ + (v₀ - vel r s c b 0) * t + pos r s c b t - pos r s c b 0,
      fun t => v₀ + vel r s c b t - vel r s c b 0, by simp, by simp, h2.symm, h1.symm,
      fun t _ => ⟨?_, ?_⟩⟩
    · exact ((((hasDerivAt_id t).const_mul (v₀ - vel r s c b 0)).const_add x₀).add (hp t)
        |>.sub_const (pos r s c b 0)).congr_deriv (by simp; ring)
    · exact (((hv t).const_add v₀).sub_const (vel r s c b 0))
