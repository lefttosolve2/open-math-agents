import OMAStatements.S_mo_315224
import Mathlib

namespace W224A

lemma near_lift (f g : C(Circle, Circle)) (hd : dist f g < 1) :
    ∃ h : C(Circle, ℝ), ∀ z, g z = f z * Circle.exp (h z) := by
  have hq : ∀ z, (((f z)⁻¹ * g z : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro z
    have h1 : dist (f z) (g z) < 1 := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist z) hd
    have h1' : dist (f z : ℂ) (g z : ℂ) < 1 := h1
    rw [dist_eq_norm] at h1'
    have hf : ((f z : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have h2 : (((f z)⁻¹ * g z : Circle) : ℂ) = 1 - ((f z : ℂ))⁻¹ * ((f z : ℂ) - (g z : ℂ)) := by
      rw [Circle.coe_mul, Circle.coe_inv, mul_sub, inv_mul_cancel₀ hf]; ring
    have h3 : ‖((f z : ℂ))⁻¹ * ((f z : ℂ) - (g z : ℂ))‖ < 1 := by
      rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]; exact h1'
    rw [h2, Complex.mem_slitPlane_iff]
    left
    have := Complex.abs_re_le_norm (((f z : ℂ))⁻¹ * ((f z : ℂ) - (g z : ℂ)))
    rw [Complex.sub_re, Complex.one_re]
    linarith [le_abs_self (((f z : ℂ))⁻¹ * ((f z : ℂ) - (g z : ℂ))).re]
  refine ⟨⟨fun z => Complex.arg (((f z)⁻¹ * g z : Circle) : ℂ), ?_⟩, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    refine ContinuousAt.comp (f := fun z => (((f z)⁻¹ * g z : Circle) : ℂ)) (Complex.continuousAt_arg (hq z)) ?_
    exact (continuous_subtype_val.comp ((f.continuous.inv).mul g.continuous)).continuousAt
  · intro z
    simp only [ContinuousMap.coe_mk]
    rw [Circle.exp_arg]
    group

def U (t : C(Circle, Circle)) : Set C(Circle, Circle) :=
  {f | ∃ h : C(Circle, ℝ), ∀ z, f z = t z * Circle.exp (h z)}

lemma U_trans (t f g : C(Circle, Circle)) (hd : dist f g < 1) (hf : f ∈ U t) : g ∈ U t := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨k, hk⟩ := near_lift f g hd
  refine ⟨h + k, fun z => ?_⟩
  rw [hk z, hh z, ContinuousMap.add_apply, Circle.exp_add, mul_assoc]

lemma U_clopen (t : C(Circle, Circle)) : IsClopen (U t) := by
  constructor
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro f hf
    refine ⟨1, one_pos, fun g hg hgU => hf ?_⟩
    rw [Metric.mem_ball] at hg
    exact U_trans t g f hg hgU
  · rw [Metric.isOpen_iff]
    intro f hf
    refine ⟨1, one_pos, fun g hg => ?_⟩
    rw [Metric.mem_ball, dist_comm] at hg
    exact U_trans t f g hg hf

lemma no_log (h : C(Circle, ℝ)) (hh : ∀ z, z = Circle.exp (h z)) : False := by
  let k : ℝ → ℝ := fun s => h (Circle.exp s) - s
  have kc : Continuous k := (h.continuous.comp Circle.exp.continuous).sub continuous_id
  have ke : ∀ s, Circle.exp (k s) = 1 := by
    intro s
    simp only [k, Circle.exp_sub, ← hh]
    exact div_self' _
  have k2 : k (2 * Real.pi) = k 0 - 2 * Real.pi := by
    simp only [k, Circle.exp_two_pi, Circle.exp_zero]; ring
  have hmem : k 0 - Real.pi ∈ Set.Icc (k (2 * Real.pi)) (k 0) := by
    rw [k2]; constructor <;> linarith [Real.pi_pos]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos] : (0:ℝ) ≤ 2 * Real.pi)
    kc.continuousOn hmem
  have e1 := ke s
  rw [hs, Circle.exp_sub, ke 0] at e1
  have e2 : Circle.exp Real.pi = 1 := by
    have := congrArg (fun x => x⁻¹) e1
    simpa using this
  have e3 := Circle.arg_exp (x := Real.pi) (by linarith [Real.pi_pos]) le_rfl
  rw [e2, Circle.coe_one, Complex.arg_one] at e3
  exact Real.pi_ne_zero e3.symm

end W224A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) := by
  intro H
  obtain ⟨t, ht⟩ := H 1 Circle
  have hc := (W224A.U_clopen t).connectedComponent_subset
    (show t ∈ W224A.U t from ⟨0, fun z => by simp⟩) (ht (ContinuousMap.id Circle))
  obtain ⟨h, hh⟩ := hc
  refine W224A.no_log h (fun z => ?_)
  have := hh z
  simp only [ContinuousMap.mul_apply, ContinuousMap.id_apply] at this
  rw [mul_comm (t z)] at this
  exact mul_right_cancel this
