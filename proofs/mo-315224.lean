import OMAStatements.S_mo_315224
import Mathlib

namespace OMA.Aux315224

lemma circle_slit (w : Circle) (hw : (w : ℂ) ≠ -1) : (w : ℂ) ∈ Complex.slitPlane := by
  by_contra hcon
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hcon
  obtain ⟨hre, him⟩ := hcon
  have h1 := Circle.normSq_coe w
  rw [Complex.normSq_apply, him] at h1
  have h3 : ((w : ℂ).re + 1) * ((w : ℂ).re - 1) = 0 := by linear_combination h1
  have h2 : (w : ℂ).re = -1 := by
    rcases mul_eq_zero.1 h3 with h | h <;> linarith
  exact hw (Complex.ext (by simp [h2]) (by simp [him]))

/-- Two circle-valued maps at uniform distance below 2 differ by a map with a continuous logarithm. -/
lemma lift_of_dist_lt (f f' : C(Circle, Circle)) (hd : dist f f' < 2) :
    ∃ h : C(Circle, ℝ), ∀ z, f' z = f z * Circle.exp (h z) := by
  have hne : ∀ z, ((f' z / f z : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro z
    refine circle_slit _ fun hw => ?_
    rw [Circle.coe_div] at hw
    have hf : (f' z : ℂ) = -(f z : ℂ) := by
      have := (div_eq_iff (Circle.coe_ne_zero (f z))).1 hw
      rw [this]; ring
    have hdz : dist (f z) (f' z) < 2 := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist z) hd
    have he : dist (f z) (f' z) = dist (f z : ℂ) (f' z : ℂ) := rfl
    rw [he, hf, Complex.dist_eq, sub_neg_eq_add, ← two_mul, norm_mul, Circle.norm_coe] at hdz
    simp at hdz
  have hc : Continuous fun z : Circle => ((f' z / f z : Circle) : ℂ) :=
    continuous_subtype_val.comp ((map_continuous f').div' (map_continuous f))
  refine ⟨⟨fun z => Complex.arg ((f' z / f z : Circle) : ℂ), ?_⟩, ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    exact ContinuousAt.comp (g := Complex.arg)
      (f := fun z : Circle => ((f' z / f z : Circle) : ℂ))
      (Complex.continuousAt_arg (hne z)) hc.continuousAt
  · intro z
    simp only [ContinuousMap.coe_mk]
    rw [Circle.exp_arg, mul_div_cancel]

/-- Maps differing from `t` by a map with a continuous logarithm. -/
def U (t : C(Circle, Circle)) : Set C(Circle, Circle) :=
  {f | ∃ h : C(Circle, ℝ), ∀ z, f z = t z * Circle.exp (h z)}

lemma U_step (t f f' : C(Circle, Circle)) (hf : f ∈ U t) (hd : dist f f' < 2) : f' ∈ U t := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨h', hh'⟩ := lift_of_dist_lt f f' hd
  refine ⟨h + h', fun z => ?_⟩
  rw [hh' z, hh z, ContinuousMap.add_apply, Circle.exp_add, mul_assoc]

lemma U_clopen (t : C(Circle, Circle)) : IsClopen (U t) := by
  constructor
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro f hf
    exact ⟨2, by norm_num, fun f' hf' hf'U => hf (U_step t f' f hf'U hf')⟩
  · rw [Metric.isOpen_iff]
    intro f hf
    exact ⟨2, by norm_num, fun f' hf' => U_step t f f' hf (by rw [dist_comm]; exact hf')⟩

lemma no_log (h : C(Circle, ℝ)) (hz : ∀ z : Circle, Circle.exp (h z) = z) : False := by
  have hk : ∀ x : ℝ, ∃ m : ℤ, h (Circle.exp x) = x + m * (2 * Real.pi) := fun x =>
    Circle.exp_eq_exp.1 (hz (Circle.exp x))
  obtain ⟨m0, hm0⟩ := hk 0
  rw [Circle.exp_zero] at hm0
  have hpi : 0 < 2 * Real.pi := by positivity
  have hu : Continuous (fun x : ℝ => (h (Circle.exp x) - x) / (2 * Real.pi)) :=
    (((map_continuous h).comp (map_continuous Circle.exp)).sub continuous_id).div_const _
  have hivt := intermediate_value_Icc' hpi.le hu.continuousOn
  have hmem : (m0 : ℝ) - 1 / 2 ∈ Set.Icc ((h (Circle.exp (2 * Real.pi)) - 2 * Real.pi) / (2 * Real.pi))
      ((h (Circle.exp 0) - 0) / (2 * Real.pi)) := by
    rw [Circle.exp_two_pi, Circle.exp_zero, hm0]
    constructor
    · rw [div_le_iff₀ hpi]; nlinarith
    · rw [le_div_iff₀ hpi]; nlinarith
  obtain ⟨x, -, hx⟩ := hivt hmem
  have hx' : (h (Circle.exp x) - x) / (2 * Real.pi) = m0 - 1 / 2 := hx
  obtain ⟨m, hm⟩ := hk x
  rw [hm, div_eq_iff hpi.ne'] at hx'
  have h1 : (m : ℝ) = m0 - 1 / 2 :=
    mul_right_cancel₀ hpi.ne' (by linarith : (m : ℝ) * (2 * Real.pi) = (m0 - 1 / 2) * (2 * Real.pi))
  have h2 : (2 * m : ℤ) = 2 * m0 - 1 := by
    exact_mod_cast (by linarith : (2 * (m : ℝ)) = 2 * m0 - 1)
  omega

end OMA.Aux315224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) := by
  intro hmain
  obtain ⟨t, ht⟩ := hmain 1 Circle
  have htU : t ∈ OMA.Aux315224.U t := ⟨0, fun z => by simp⟩
  have hsub : connectedComponent t ⊆ OMA.Aux315224.U t :=
    (OMA.Aux315224.U_clopen t).connectedComponent_subset htU
  obtain ⟨h, hh⟩ := hsub (ht (ContinuousMap.id Circle))
  refine OMA.Aux315224.no_log h fun z => ?_
  have := hh z
  simp only [ContinuousMap.mul_apply, ContinuousMap.id_apply] at this
  rw [mul_comm] at this
  exact (mul_left_cancel this).symm
