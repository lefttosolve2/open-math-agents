import OMAStatements.S_mo_362919
import Mathlib

open OMA.S_mo_362919

private lemma range_of_drift (T : ℝ) (h : ℝ → ℝ) (hc : Continuous h)
    (hE : 0 < (∫ t in (0 : ℝ)..T, (h t) ^ 2)) :
    values T h = Set.Ioi 0 := by
  ext r
  constructor
  · rintro ⟨z, _, _, rfl⟩
    exact Real.exp_pos _
  · intro hr
    have hr' : 0 < r := hr
    let E := ∫ t in (0 : ℝ)..T, (h t) ^ 2
    let c := (Real.log r + E / 2) / E
    let z := fun t : ℝ => c * (∫ u in (0 : ℝ)..t, h u)
    have hz (t : ℝ) : HasDerivAt z (c * h t) t :=
      (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul c
    have hd : deriv z = fun t => c * h t := funext fun t => (hz t).deriv
    refine ⟨z, by simp [z], contDiff_one_iff_deriv.mpr ⟨fun t => (hz t).differentiableAt,
      hd ▸ continuous_const.mul hc⟩, ?_⟩
    have heq (t : ℝ) : h t * deriv z t = c * (h t) ^ 2 := by rw [hd]; dsimp; ring
    rw [density, intervalIntegral.integral_congr (fun t _ => heq t), intervalIntegral.integral_const_mul]
    change Real.exp (c * E - E / 2) = r
    have hn : E ≠ 0 := ne_of_gt hE
    simp [c, hn, Real.exp_log hr']

theorem OMA.solution : type_of% @OMA.S_mo_362919.main := by
  intro T hT
  refine ⟨range_of_drift T, ?_⟩
  have hE : 0 < (∫ _t in (0 : ℝ)..T, (1 : ℝ) ^ 2) := by simpa using hT
  rw [range_of_drift T (fun _ => 1) continuous_const hE]
  exact not_bddAbove_Ioi (0 : ℝ)
