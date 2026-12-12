-- Upstream: statements/mo-82502.lean (declaration OMA.S_mo_82502.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_82502
import Mathlib

open OMA.S_mo_82502 Set

theorem OMA.solution : type_of% @OMA.S_mo_82502.main := by
  intro r s c b T x₀ v₀ x₁ v₁ hc hT
  have hR : ∀ u : ℝ, 0 < rad u := fun u => Real.sqrt_pos.2 (by positivity)
  have hR2 : ∀ u : ℝ, rad u ^ 2 = 1 + u ^ 2 := fun u => Real.sq_sqrt (by positivity)
  have hS : ∀ u : ℝ, 0 < u + rad u := fun u => by nlinarith [hR u, hR2 u]
  have drad : ∀ u : ℝ, HasDerivAt rad (u / rad u) u := fun u => by
    have h : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add 1
    refine (h.sqrt (by positivity)).congr_deriv ?_
    have := (hR u).ne'
    unfold rad at *
    field_simp
  have dash : ∀ u : ℝ, HasDerivAt ash (1 / rad u) u := fun u => by
    refine (((hasDerivAt_id u).add (drad u)).log (hS u).ne').congr_deriv ?_
    have := (hR u).ne'
    have := (hS u).ne'
    simp only [Pi.add_apply, id]
    field_simp
    ring
  have df : ∀ u : ℝ, HasDerivAt f (ash u) u := fun u => by
    refine (((hasDerivAt_id u).mul (dash u)).sub (drad u)).congr_deriv ?_
    have := (hR u).ne'
    try simp only [id]
    field_simp
    ring
  have dg : ∀ u : ℝ, HasDerivAt g (rad u) u := fun u => by
    refine ((((hasDerivAt_id u).mul (drad u)).add (dash u)).div_const 2).congr_deriv ?_
    have := (hR u).ne'
    try simp only [id]
    field_simp
    nlinarith [hR2 u]
  have dlin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => b + c * t) c t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul c).const_add b
  have dpos : ∀ t, HasDerivAt (pos r s c b) (vel r s c b t) t := fun t => by
    refine (((((df _).comp t (dlin t)).const_mul r).add
      (((dg _).comp t (dlin t)).const_mul s)).div_const (c ^ 2)).congr_deriv ?_
    have := hc.ne'
    unfold vel
    field_simp
  have dvel : ∀ t, HasDerivAt (vel r s c b) (acc r s c b t) t := fun t => by
    refine (((((dash _).comp t (dlin t)).const_mul r).add
      (((drad _).comp t (dlin t)).const_mul s)).div_const c).congr_deriv ?_
    have := (hR (b + c * t)).ne'
    have := hc.ne'
    unfold acc
    field_simp
  have dV : ∀ t, HasDerivAt (fun t => v₀ + vel r s c b t - vel r s c b 0) (acc r s c b t) t :=
    fun t => ((dvel t).const_add v₀).sub_const (vel r s c b 0)
  have dX : ∀ t, HasDerivAt (fun t => x₀ + (v₀ - vel r s c b 0) * t + pos r s c b t
      - pos r s c b 0) (v₀ + vel r s c b t - vel r s c b 0) t := fun t => by
    refine (((((hasDerivAt_id t).const_mul (v₀ - vel r s c b 0)).const_add x₀).add
      (dpos t)).sub_const (pos r s c b 0)).congr_deriv ?_
    ring
  constructor
  · rintro ⟨x, v, hx0, hv0, hxT, hvT, hd⟩
    have k1 := eq_of_has_deriv_right_eq (f := v) (f' := acc r s c b) (a := 0) (b := T)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
      (fun t _ => (dV t).hasDerivWithinAt)
      (fun t ht => (hd t ht).2.continuousAt.continuousWithinAt)
      (fun t _ => (dV t).continuousAt.continuousWithinAt) (by simp [hv0])
    have k2 := eq_of_has_deriv_right_eq (f := x) (f' := v) (a := 0) (b := T)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => by
        rw [k1 t (Ico_subset_Icc_self ht)]
        exact (dX t).hasDerivWithinAt)
      (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
      (fun t _ => (dX t).continuousAt.continuousWithinAt) (by simp [hx0])
    have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    exact ⟨by rw [← hvT, k1 T hTT], by rw [← hxT, k2 T hTT]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, by ring, by ring, h2.symm, h1.symm, fun t _ => ⟨dX t, dV t⟩⟩
