import OMAStatements.S_mo_479441
import Mathlib

-- Credit: @treybeathard-jpg
-- Thanks to @samuelmichelich for pointing out the zero mode in desk note #1799447.
namespace OMA.S_mo_479441
open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal ContDiff Topology
noncomputable section

lemma cut_reg {ρ : ℝ → ℝ} (hd : ContDiff ℝ 1 ρ)
    (hc : ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, ρ x = 0) {r : ℝ} (hr : 0 ≤ r) :
    ContDiff ℝ 1 (cut ρ r) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [show cut ρ 0 = (fun _ => ρ 0) by funext x; simp [cut]]
    exact contDiff_const
  obtain ⟨R, hR, he⟩ := hc
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases hs : 0 < s
  · have H : ContDiffAt ℝ 1 (fun x : ℝ => ρ (r / x)) s :=
      hd.contDiffAt.comp s (contDiffAt_const.div contDiffAt_id hs.ne')
    apply H.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with x hx
    simp [cut, h.ne', not_le.mpr hx]
  · have hs' : s < r / R := (le_of_not_gt hs).trans_lt (div_pos h hR)
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hs'] with x hx
    by_cases hx' : x ≤ 0
    · simp [cut, h.ne', hx']
    · have hh : R ≤ r / x :=
        (le_div_iff₀ (lt_of_not_ge hx')).mpr (by rw [mul_comm]; exact ((lt_div_iff₀ hR).mp hx).le)
      simp [cut, h.ne', hx', he _ hh]

lemma cut_mono {ρ : ℝ → ℝ} (hn : ∀ x ≥ 0, 0 ≤ ρ x) (ha : AntitoneOn ρ (Ici 0))
    {r : ℝ} (hr : 0 ≤ r) :
    (∀ x, 0 ≤ cut ρ r x) ∧ Monotone (cut ρ r) := by
  have hp : ∀ x, 0 ≤ cut ρ r x := by
    intro x
    unfold cut
    split_ifs with h hx
    · exact hn 0 le_rfl
    · exact le_rfl
    · exact hn _ (div_nonneg hr (le_of_not_ge hx))
  refine ⟨hp, ?_⟩
  intro x y hxy
  by_cases hz : r = 0
  · simp [cut, hz]
  by_cases hx : x ≤ 0
  · simpa only [cut, if_neg hz, if_pos hx] using hp y
  have hx' := lt_of_not_ge hx
  have hy := hx'.trans_le hxy
  simp only [cut, if_neg hz, if_neg hx, if_neg (not_le.mpr hy)]
  exact ha (div_nonneg hr hy.le) (div_nonneg hr hx'.le) (div_le_div_of_nonneg_left hr hx' hxy)

lemma symbol_variance {ρ : ℝ → ℝ} (hd : ContDiff ℝ 1 ρ) (hn : ∀ x ≥ 0, 0 ≤ ρ x)
    (ha : AntitoneOn ρ (Ici 0)) (hc : ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, ρ x = 0)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    (∫ s in (0:ℝ)..t, symbol ρ r s ^ 2) =
      (if r = 0 then 0 else ρ (r/t)) ^ 2 / (1 + r ^ 2) := by
  by_cases hz : r = 0
  · subst r
    rw [show symbol ρ 0 = (fun _ => 0) by
      funext s
      simp [symbol, show cut ρ 0 = (fun _ => ρ 0) by funext x; simp [cut]]]
    simp
  have hu := cut_reg hd hc hr
  obtain ⟨hp, hm⟩ := cut_mono hn ha hr
  let F := fun x => cut ρ r x ^ 2
  have hF : ContDiff ℝ 1 F := hu.pow 2
  have eq : ∀ s, symbol ρ r s ^ 2 = deriv F s / (1 + r ^ 2) := by
    intro s
    have h' : HasDerivAt F (2 * cut ρ r s * deriv (cut ρ r) s) s := by
      simpa [F, Pi.pow_def] using (((hu.differentiable one_ne_zero) s).hasDerivAt.pow 2)
    have ha' := hm.deriv_nonneg (x := s)
    unfold symbol
    rw [div_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) ha') (hp s)),
      Real.sq_sqrt (by positivity), h'.deriv]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_deriv_eq_sub
    (fun s _ => hF.differentiable one_ne_zero s) ((hF.continuous_deriv le_rfl).intervalIntegrable _ _)]
  simp [F, cut, hz, not_le.mpr ht]

lemma field_map {ι : Type} (r a : ι → ℝ) :
    (field r).map (multiplier a) =
    Measure.infinitePi (fun i => gaussianReal 0
      (Real.toNNReal (a i ^ 2 / (1 + r i ^ 2)))) := by
  unfold field multiplier
  rw [Measure.infinitePi_map_pi (f := fun i (x : ℝ) => a i * x) _ (by intro i; fun_prop)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  ring

lemma gaussian_zero_ne_one : gaussianReal 0 0 ≠ gaussianReal 0 1 := by
  intro he
  have hv : Var[id; gaussianReal 0 0] = Var[id; gaussianReal 0 1] := by rw [he]
  simp [variance_id_gaussianReal] at hv

end
end OMA.S_mo_479441
open OMA.S_mo_479441 MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_479441.main := by
  intro ι Ω _ _ P _ W t ht hw ρ h0 r hr
  have hz : ∀ i, r i = 0 → P.map (fun ξ => integralField W ρ r ξ i) = Measure.dirac 0 ∧
      ((field r).map (multiplier fun j => ρ (r j / t))).map (fun z => z i) =
        gaussianReal 0 1 := by
    intro i hi
    constructor
    · have he : symbol ρ 0 = fun _ => 0 := by
        funext s
        simp [symbol, show cut ρ 0 = (fun _ => ρ 0) by funext x; simp [cut]]
      have hv := ((hw (fun _ _ => 0) fun _ => continuous_const).2 i).map_eq
      simp only [integralField, hi, he]
      simpa [gaussianReal_zero_var] using hv
    · rw [field_map, Measure.infinitePi_map_eval]
      simp [hi, h0]
  refine ⟨hz, ?_⟩
  intro hd hn ha hc
  let m := fun i => if r i = 0 then 0 else ρ (r i / t)
  have hu : ∀ i, Continuous (symbol ρ (r i)) := by
    intro i
    have H := cut_reg hd hc (hr i)
    exact ((continuous_const.mul (H.continuous_deriv le_rfl)).mul
      H.continuous).sqrt.div_const _
  obtain ⟨hi, hl⟩ := hw (fun i => symbol ρ (r i)) hu
  have hmap : P.map (integralField W ρ r) = (field r).map (multiplier m) := by
    unfold integralField
    rw [hi.map_fun_eq_infinitePi_map₀' (fun i => (hl i).aemeasurable), field_map]
    congr 1
    funext i
    rw [(hl i).map_eq, symbol_variance hd hn ha hc (hr i) ht]
  refine ⟨hmap, ?_, ?_⟩
  · intro he i hi'
    apply gaussian_zero_ne_one
    rw [gaussianReal_zero_var, ← (hz i hi').2, ← he, hmap, field_map,
      Measure.infinitePi_map_eval]
    simp [m, hi', gaussianReal_zero_var]
  · intro hh
    simpa [m, hh] using hmap
