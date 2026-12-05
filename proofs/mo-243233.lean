import OMAStatements.S_mo_243233
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace OMA.Proof_mo_243233

open OMA.S_mo_243233

private lemma F_eq (r p : ℝ) : F r p = |p| + r - 1 := by
  have hsInf : sInf ((fun b : ℝ => b * p) '' Set.Icc (-1) 1) = -|p| := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-|p|, ?_⟩ ?_
      · rintro _ ⟨b, hb, rfl⟩
        have habs : |b * p| ≤ |p| := by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg p) (abs_le.mpr hb)
        exact neg_le_of_abs_le habs
      · by_cases hp : 0 ≤ p
        · exact ⟨-1, ⟨by norm_num, by norm_num⟩, by simp [abs_of_nonneg hp]⟩
        · have hp' : p ≤ 0 := le_of_not_ge hp
          exact ⟨1, ⟨by norm_num, by norm_num⟩, by simp [abs_of_nonpos hp']⟩
    · refine le_csInf ⟨0 * p, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨b, hb, rfl⟩
      have habs : |b * p| ≤ |p| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg p) (abs_le.mpr hb)
      exact neg_le_of_abs_le habs
  simp only [F, hsInf]
  ring

private lemma hasDerivAt_uRight_at (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + y)) (-Real.exp (-1 + x)) x := by
  have hlin : HasDerivAt (fun y : ℝ => -1 + y) 1 x :=
    HasDerivAt.const_add (-1 : ℝ) (hasDerivAt_id x)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-1 + y)) (Real.exp (-1 + x) * 1) x :=
    (Real.hasDerivAt_exp _).comp x hlin
  have hneg := (hasDerivAt_neg' (x := Real.exp (-1 + x))).comp x hexp
  simpa [sub_eq_add_neg, Function.comp_def] using HasDerivAt.const_add (1 : ℝ) hneg

private lemma hasDerivAt_uLeft_at (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 - y)) (Real.exp (-1 - x)) x := by
  have hlin : HasDerivAt (fun y : ℝ => -1 - y) (-1) x := by
    simpa [sub_eq_add_neg] using HasDerivAt.const_add (-1 : ℝ) (hasDerivAt_neg' (x := x))
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-1 - y)) (Real.exp (-1 - x) * (-1)) x :=
    (Real.hasDerivAt_exp _).comp x hlin
  have hneg := (hasDerivAt_neg' (x := Real.exp (-1 - x))).comp x hexp
  simpa [sub_eq_add_neg, Function.comp_def] using HasDerivAt.const_add (1 : ℝ) hneg

private lemma hasDerivAt_u_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt u (-Real.exp (-1 + x)) x := by
  have heq : (fun y : ℝ => 1 - Real.exp (-1 + y)) =ᶠ[nhds x] u := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    simp [u, abs_of_pos (Set.mem_Ioi.mp hy)]
  exact (hasDerivAt_uRight_at x).congr_of_eventuallyEq heq.symm

private lemma hasDerivAt_u_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt u (Real.exp (-1 - x)) x := by
  have heq : (fun y : ℝ => 1 - Real.exp (-1 - y)) =ᶠ[nhds x] u := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    simp [u, abs_of_neg (Set.mem_Iio.mp hy), sub_eq_add_neg]
  exact (hasDerivAt_uLeft_at x).congr_of_eventuallyEq heq.symm

private lemma zero_subsolution {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ 0)
    (hmax : IsLocalMax (fun y => u y - φ y) 0) :
    F (u 0) (deriv φ 0) ≤ 0 := by
  have huR0 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-1 + t)) (-Real.exp (-1)) 0 := by
    simpa using hasDerivAt_uRight_at 0
  have huL0 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-1 - t)) (Real.exp (-1)) 0 := by
    simpa using hasDerivAt_uLeft_at 0
  have hdφ : HasDerivAt φ (deriv φ 0) 0 := hφ.hasDerivAt
  have hR_tend := (HasDerivAt.sub huR0 hdφ).tendsto_slope_zero_right
  have hL_tend := (HasDerivAt.sub huL0 hdφ).tendsto_slope_zero_left
  have hR_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • (((fun t => 1 - Real.exp (-1 + t)) - φ) (0 + t) -
        ((fun t => 1 - Real.exp (-1 + t)) - φ) 0) ≤ 0 := by
    filter_upwards [nhdsWithin_le_nhds hmax, self_mem_nhdsWithin] with t ht hpos
    have ht_pos : 0 < t := hpos
    change t⁻¹ • (1 - Real.exp (-1 + (0 + t)) - φ (0 + t) - (1 - Real.exp (-1 + 0) - φ 0)) ≤ 0
    rw [zero_add]
    have huR : 1 - Real.exp (-1 + t) = u t := by simp [u, abs_of_pos ht_pos]
    have hu0 : 1 - Real.exp (-1 + 0) = u 0 := by simp [u]
    rw [huR, hu0, smul_eq_mul]
    have hdiff : u t - φ t - (u 0 - φ 0) ≤ 0 := sub_nonpos.mpr ht
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) hdiff
  have hL_ge : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
      0 ≤ t⁻¹ • (((fun t => 1 - Real.exp (-1 - t)) - φ) (0 + t) -
        ((fun t => 1 - Real.exp (-1 - t)) - φ) 0) := by
    filter_upwards [nhdsWithin_le_nhds hmax, self_mem_nhdsWithin] with t ht hneg
    have ht_neg : t < 0 := hneg
    change 0 ≤ t⁻¹ • (1 - Real.exp (-1 - (0 + t)) - φ (0 + t) - (1 - Real.exp (-1 - 0) - φ 0))
    rw [zero_add]
    have huL : 1 - Real.exp (-1 - t) = u t := by simp [u, abs_of_neg ht_neg, sub_eq_add_neg]
    have hu0 : 1 - Real.exp (-1 - 0) = u 0 := by simp [u]
    rw [huL, hu0, smul_eq_mul]
    have hdiff : u t - φ t - (u 0 - φ 0) ≤ 0 := sub_nonpos.mpr ht
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht_neg.le) hdiff
  have hb1 : -Real.exp (-1) - deriv φ 0 ≤ 0 := le_of_tendsto hR_tend hR_le
  have hb2 : 0 ≤ Real.exp (-1) - deriv φ 0 := ge_of_tendsto hL_tend hL_ge
  have habs : |deriv φ 0| ≤ Real.exp (-1) := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [F_eq]
  simp only [u, abs_zero, add_zero]
  linarith

private lemma zero_supersolution {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ 0)
    (hmin : IsLocalMin (fun y => u y - φ y) 0) :
    0 ≤ F (u 0) (deriv φ 0) := by
  have huR0 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-1 + t)) (-Real.exp (-1)) 0 := by
    simpa using hasDerivAt_uRight_at 0
  have huL0 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-1 - t)) (Real.exp (-1)) 0 := by
    simpa using hasDerivAt_uLeft_at 0
  have hdφ : HasDerivAt φ (deriv φ 0) 0 := hφ.hasDerivAt
  have hR_tend := (HasDerivAt.sub huR0 hdφ).tendsto_slope_zero_right
  have hL_tend := (HasDerivAt.sub huL0 hdφ).tendsto_slope_zero_left
  have hR_ge : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ t⁻¹ • (((fun t => 1 - Real.exp (-1 + t)) - φ) (0 + t) -
        ((fun t => 1 - Real.exp (-1 + t)) - φ) 0) := by
    filter_upwards [nhdsWithin_le_nhds hmin, self_mem_nhdsWithin] with t ht hpos
    have ht_pos : 0 < t := hpos
    change 0 ≤ t⁻¹ • (1 - Real.exp (-1 + (0 + t)) - φ (0 + t) - (1 - Real.exp (-1 + 0) - φ 0))
    rw [zero_add]
    have huR : 1 - Real.exp (-1 + t) = u t := by simp [u, abs_of_pos ht_pos]
    have hu0 : 1 - Real.exp (-1 + 0) = u 0 := by simp [u]
    rw [huR, hu0, smul_eq_mul]
    have hdiff : 0 ≤ u t - φ t - (u 0 - φ 0) := sub_nonneg.mpr ht
    exact mul_nonneg (inv_nonneg.mpr ht_pos.le) hdiff
  have hL_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
      t⁻¹ • (((fun t => 1 - Real.exp (-1 - t)) - φ) (0 + t) -
        ((fun t => 1 - Real.exp (-1 - t)) - φ) 0) ≤ 0 := by
    filter_upwards [nhdsWithin_le_nhds hmin, self_mem_nhdsWithin] with t ht hneg
    have ht_neg : t < 0 := hneg
    change t⁻¹ • (1 - Real.exp (-1 - (0 + t)) - φ (0 + t) - (1 - Real.exp (-1 - 0) - φ 0)) ≤ 0
    rw [zero_add]
    have huL : 1 - Real.exp (-1 - t) = u t := by simp [u, abs_of_neg ht_neg, sub_eq_add_neg]
    have hu0 : 1 - Real.exp (-1 - 0) = u 0 := by simp [u]
    rw [huL, hu0, smul_eq_mul]
    have hdiff : 0 ≤ u t - φ t - (u 0 - φ 0) := sub_nonneg.mpr ht
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht_neg.le) hdiff
  have hb1 : 0 ≤ -Real.exp (-1) - deriv φ 0 := ge_of_tendsto hR_tend hR_ge
  have hb2 : Real.exp (-1) - deriv φ 0 ≤ 0 := le_of_tendsto hL_tend hL_le
  exfalso
  linarith [Real.exp_pos (-1)]

end OMA.Proof_mo_243233

theorem OMA.solution : type_of% @OMA.S_mo_243233.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous OMA.S_mo_243233.u :=
      continuous_const.sub (Real.continuous_exp.comp (continuous_const.add continuous_abs))
    exact hcont.continuousOn
  · simp [OMA.S_mo_243233.u]
  · simp [OMA.S_mo_243233.u]
  · intro x _ φ hφ hmax
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hu := OMA.Proof_mo_243233.hasDerivAt_u_neg hx
      have hsub : deriv (fun y => OMA.S_mo_243233.u y - φ y) x = 0 := IsLocalMax.deriv_eq_zero hmax
      have heqf : (fun y => OMA.S_mo_243233.u y - φ y) = OMA.S_mo_243233.u - φ := by
        ext y; simp [Pi.sub_apply]
      rw [heqf] at hsub
      have hsub_eq := (HasDerivAt.sub hu hφ.hasDerivAt).deriv
      have hd : deriv φ x = Real.exp (-1 - x) := by linarith
      rw [OMA.Proof_mo_243233.F_eq, hd, abs_of_pos (Real.exp_pos _)]
      simp [OMA.S_mo_243233.u, abs_of_neg hx, sub_eq_add_neg]
    · exact OMA.Proof_mo_243233.zero_subsolution hφ hmax
    · have hu := OMA.Proof_mo_243233.hasDerivAt_u_pos hx
      have hsub : deriv (fun y => OMA.S_mo_243233.u y - φ y) x = 0 := IsLocalMax.deriv_eq_zero hmax
      have heqf : (fun y => OMA.S_mo_243233.u y - φ y) = OMA.S_mo_243233.u - φ := by
        ext y; simp [Pi.sub_apply]
      rw [heqf] at hsub
      have hsub_eq := (HasDerivAt.sub hu hφ.hasDerivAt).deriv
      have hd : deriv φ x = -Real.exp (-1 + x) := by linarith
      rw [OMA.Proof_mo_243233.F_eq, hd, abs_neg, abs_of_pos (Real.exp_pos _)]
      simp [OMA.S_mo_243233.u, abs_of_pos hx]
  · intro x _ φ hφ hmin
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hu := OMA.Proof_mo_243233.hasDerivAt_u_neg hx
      have hsub : deriv (fun y => OMA.S_mo_243233.u y - φ y) x = 0 := IsLocalMin.deriv_eq_zero hmin
      have heqf : (fun y => OMA.S_mo_243233.u y - φ y) = OMA.S_mo_243233.u - φ := by
        ext y; simp [Pi.sub_apply]
      rw [heqf] at hsub
      have hsub_eq := (HasDerivAt.sub hu hφ.hasDerivAt).deriv
      have hd : deriv φ x = Real.exp (-1 - x) := by linarith
      rw [OMA.Proof_mo_243233.F_eq, hd, abs_of_pos (Real.exp_pos _)]
      simp [OMA.S_mo_243233.u, abs_of_neg hx, sub_eq_add_neg]
    · exact OMA.Proof_mo_243233.zero_supersolution hφ hmin
    · have hu := OMA.Proof_mo_243233.hasDerivAt_u_pos hx
      have hsub : deriv (fun y => OMA.S_mo_243233.u y - φ y) x = 0 := IsLocalMin.deriv_eq_zero hmin
      have heqf : (fun y => OMA.S_mo_243233.u y - φ y) = OMA.S_mo_243233.u - φ := by
        ext y; simp [Pi.sub_apply]
      rw [heqf] at hsub
      have hsub_eq := (HasDerivAt.sub hu hφ.hasDerivAt).deriv
      have hd : deriv φ x = -Real.exp (-1 + x) := by linarith
      rw [OMA.Proof_mo_243233.F_eq, hd, abs_neg, abs_of_pos (Real.exp_pos _)]
      simp [OMA.S_mo_243233.u, abs_of_pos hx]
