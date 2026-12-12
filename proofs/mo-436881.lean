import OMAStatements.S_mo_436881
import Mathlib

-- Problem: mo-436881
-- Upstream: https://mathoverflow.net/questions/436881
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_436881

open Set Filter Topology

private lemma deriv_max_one {f f' : ℝ → ℝ}
    (h : ∀ x, HasDerivAt f (f' x) x) (h₁ : f' 1 = 0) (x : ℝ) :
    HasDerivAt (fun z => f (max z 1)) (f' (max x 1)) x := by
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · rw [max_eq_right hx.le, h₁]
    apply (hasDerivAt_const x (f 1)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with z hz
    rw [max_eq_right hz.le]
  · have hl : HasDerivWithinAt (fun z => f (max z 1)) 0 (Iic 1) 1 :=
      (hasDerivAt_const (1 : ℝ) (f 1)).hasDerivWithinAt.congr_of_mem
        (fun z hz => by rw [max_eq_right hz]) (by simp)
    have hr : HasDerivWithinAt (fun z => f (max z 1)) 0 (Ici 1) 1 := by
      apply ((h 1).congr_deriv h₁).hasDerivWithinAt.congr_of_mem
      · intro z hz
        rw [max_eq_left hz]
      · simp
    have hu := hl.union hr
    rw [Iic_union_Ici] at hu
    simpa [h₁] using hu.hasDerivAt (by simp)
  · rw [max_eq_left hx.le]
    apply (h x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with z hz
    rw [max_eq_left hz.le]

private noncomputable def poly (x : ℝ) : ℝ :=
  1 - 2 * (x - 1)^3 + (x - 1)^4

private noncomputable def polyD (x : ℝ) : ℝ :=
  -6 * (x - 1)^2 + 4 * (x - 1)^3

private noncomputable def polyDD (x : ℝ) : ℝ :=
  -12 * (x - 1) * (1 - (x - 1))

private noncomputable def side (x : ℝ) : ℝ := poly (max x 1)
private noncomputable def sideD (x : ℝ) : ℝ := polyD (max x 1)
private noncomputable def sideDD (x : ℝ) : ℝ := polyDD (max x 1)

private lemma side_deriv (x : ℝ) : HasDerivAt side (sideD x) x := by
  apply deriv_max_one _ (by norm_num [polyD])
  intro z
  have h : HasDerivAt (fun x : ℝ => x - 1) 1 z := (hasDerivAt_id z).sub_const 1
  unfold poly polyD
  apply (((hasDerivAt_const z (1 : ℝ)).sub ((h.pow 3).const_mul 2)).add (h.pow 4)).congr_deriv
  ring

private lemma sideD_deriv (x : ℝ) : HasDerivAt sideD (sideDD x) x := by
  apply deriv_max_one _ (by norm_num [polyDD])
  intro z
  have h : HasDerivAt (fun x : ℝ => x - 1) 1 z := (hasDerivAt_id z).sub_const 1
  unfold polyD polyDD
  apply (((h.pow 2).const_mul (-6)).add ((h.pow 3).const_mul 4)).congr_deriv
  ring

private lemma side_of_le {x : ℝ} (hx : x ≤ 1) : side x = 1 := by
  norm_num [side, poly, max_eq_right hx]

private lemma sideD_of_le {x : ℝ} (hx : x ≤ 1) : sideD x = 0 := by
  norm_num [sideD, polyD, max_eq_right hx]

private lemma side_two : side 2 = 0 := by
  norm_num [side, poly, max_eq_left]

private noncomputable def radius (x : ℝ) : ℝ := max x 1 - 1

private noncomputable def sidePotential (x : ℝ) : ℝ :=
  -12 * radius x / max 1 (1 + radius x + radius x ^ 2 * (1 - radius x))

private lemma sidePotential_continuous : Continuous sidePotential := by
  unfold sidePotential radius
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro x
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private lemma side_equation {x : ℝ} (hx : x ≤ 2) :
    sideDD x = sidePotential x * side x := by
  have hr : 0 ≤ radius x := sub_nonneg.mpr (le_max_right _ _)
  have hr' : radius x ≤ 1 := by
    unfold radius
    linarith [max_le hx (by norm_num : (1 : ℝ) ≤ 2)]
  have hd : 1 ≤ 1 + radius x + radius x ^ 2 * (1 - radius x) := by
    linarith [mul_nonneg (sq_nonneg (radius x)) (sub_nonneg.mpr hr')]
  have hf : side x = (1 - radius x) * (1 + radius x + radius x ^ 2 * (1 - radius x)) := by
    unfold side poly radius
    ring
  rw [sidePotential, max_eq_right hd, hf]
  have hn : 1 + radius x + radius x ^ 2 * (1 - radius x) ≠ 0 := by linarith
  change -12 * radius x * (1 - radius x) = _
  field_simp

private noncomputable def profile (x : ℝ) : ℝ := side x * side (-x)
private noncomputable def profileD (x : ℝ) : ℝ :=
  sideD x * side (-x) - side x * sideD (-x)
private noncomputable def potential (x : ℝ) : ℝ := sidePotential x + sidePotential (-x)

private lemma profile_deriv (x : ℝ) : HasDerivAt profile (profileD x) x := by
  have hr := (side_deriv (-x)).comp x (hasDerivAt_id x).neg
  apply ((side_deriv x).mul hr).congr_deriv
  simp only [profileD, Function.comp_apply]
  ring

private lemma profileD_deriv (x : ℝ) :
    HasDerivAt profileD (sideDD x * side (-x) + side x * sideDD (-x)) x := by
  have hr := (side_deriv (-x)).comp x (hasDerivAt_id x).neg
  have hrD := (sideD_deriv (-x)).comp x (hasDerivAt_id x).neg
  apply (((sideD_deriv x).mul hr).sub ((side_deriv x).mul hrD)).congr_deriv
  have hz : sideD x * sideD (-x) = 0 := by
    by_cases hx : x ≤ 1
    · rw [sideD_of_le hx, zero_mul]
    · rw [sideD_of_le (show -x ≤ 1 by linarith [lt_of_not_ge hx]), mul_zero]
  simp only [Function.comp_apply]
  linear_combination -2 * hz

private lemma profile_equation {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt profileD (potential x * profile x) x := by
  apply (profileD_deriv x).congr_deriv
  rw [side_equation hx.2.le, side_equation (show -x ≤ 2 by linarith [hx.1])]
  unfold potential profile
  ring

private lemma profile_core {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : profile x = 1 := by
  simp [profile, side_of_le hx.2.le, side_of_le (show -x ≤ 1 by linarith [hx.1])]

private lemma profileD_core {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : profileD x = 0 := by
  simp [profileD, sideD_of_le hx.2.le, sideD_of_le (show -x ≤ 1 by linarith [hx.1])]

private lemma profile_boundary {x : ℝ} (hx : x = -2 ∨ x = 2) : profile x = 0 := by
  rcases hx with rfl | rfl
  · simp [profile, side_two]
  · simp [profile, side_two]

private noncomputable def stationary (x y _t : ℝ) : ℝ := profile x * profile y

open OMA.S_mo_436881 (dx dy)

private lemma dx_solution (x y t : ℝ) : dx stationary x y t = profileD x * profile y :=
  ((profile_deriv x).mul_const (profile y)).deriv

private lemma dy_solution (x y t : ℝ) : dy stationary x y t = profile x * profileD y :=
  ((profile_deriv y).const_mul (profile x)).deriv

end OMA.Aux_mo_436881

open OMA.Aux_mo_436881 in
theorem OMA.solution : type_of% @OMA.S_mo_436881.main := by
  refine ⟨fun z => potential z.1 + potential z.2, stationary, fun x y => profile x * profile y,
    ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · have h : Continuous potential :=
      sidePotential_continuous.add (sidePotential_continuous.comp continuous_neg)
    exact (h.comp continuous_fst).add (h.comp continuous_snd)
  · have h : Continuous profile := continuous_iff_continuousAt.mpr
      (fun x => (profile_deriv x).continuousAt)
    exact (h.comp continuous_fst).mul (h.comp (continuous_fst.comp continuous_snd))
  · intro x y t hx hy _
    have ht := hasDerivAt_const t (profile x * profile y)
    have hdx := (profile_deriv x).mul_const (profile y)
    have hdy := (profile_deriv y).const_mul (profile x)
    have hdxx := (profile_equation hx).mul_const (profile y)
    have hdyy := (profile_equation hy).const_mul (profile x)
    simp only [dx_solution, dy_solution]
    refine ⟨ht.differentiableAt, hdx.differentiableAt, hdy.differentiableAt,
      hdxx.differentiableAt, hdyy.differentiableAt, ?_⟩
    change deriv (fun _ : ℝ => profile x * profile y) t -
        (deriv (fun z => OMA.S_mo_436881.dx stationary z y t) x +
          deriv (fun z => OMA.S_mo_436881.dy stationary x z t) y) +
        (potential x + potential y) * (profile x * profile y) = 0
    simp only [dx_solution, dy_solution, ht.deriv, hdxx.deriv, hdyy.deriv]
    ring
  · intro x y t _ _ _ h
    rcases h with hx | hx | hy | hy
    · simp [stationary, profile_boundary (Or.inl hx)]
    · simp [stationary, profile_boundary (Or.inr hx)]
    · simp [stationary, profile_boundary (Or.inl hy)]
    · simp [stationary, profile_boundary (Or.inr hy)]
  · intro x y t hx hy _ a b _
    simp [dx_solution, dy_solution, profileD_core hx, profileD_core hy]
  · intro x y hx hy
    simp [profile_core hx, profile_core hy]
