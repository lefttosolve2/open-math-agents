import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace InfoTheory.Solutions.MrsGerberGeneral

open Set

/-- The summand of the natural-log entropy deficit relative to uniform. -/
noncomputable def phi (x : ℝ) : ℝ := x * Real.log x - x + 1

private lemma hasDerivAt_phi {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt phi (Real.log x) x := by
  convert ((Real.hasDerivAt_mul_log hx).sub (hasDerivAt_id x)).add_const 1 using 1
  · funext y
    simp only [phi, Pi.sub_apply, id_eq]
  · ring

/-- Subtract a quadratic from a signed copy of `phi` and use its curvature
and stationary point at 1 to bound the resulting function below by zero. -/
private lemma quadraticGap_nonneg {a b k c x : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hb₁ : 1 < b) (hx : x ∈ Icc a b)
    (hcurv : ∀ y ∈ Ioo a b, 0 ≤ k * y⁻¹ - c) :
    0 ≤ k * phi x - c / 2 * (x - 1)^2 := by
  let f (y : ℝ) := k * phi y - c / 2 * (y - 1)^2
  let f' (y : ℝ) := k * Real.log y - c * (y - 1)
  have hf : Continuous f := by
    unfold f phi
    fun_prop
  have hd {y : ℝ} (hy : 0 < y) : HasDerivAt f (f' y) y := by
    unfold f f'
    convert (((hasDerivAt_phi hy.ne').const_mul k).sub
      (((hasDerivAt_id y).sub_const 1).pow 2 |>.const_mul (c / 2))) using 1
    · funext z
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    · norm_num [id]
      ring
  have hdd {y : ℝ} (hy : 0 < y) : HasDerivAt f' (k * y⁻¹ - c) y := by
    unfold f'
    convert (((Real.hasDerivAt_log hy.ne').const_mul k).sub
      (((hasDerivAt_id y).sub_const 1).const_mul c)) using 1
    · funext z
      simp only [Pi.sub_apply, id_eq]
    · ring
  have hconv : ConvexOn ℝ (Icc a b) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hf.continuousOn
      (f' := f') (f'' := fun y ↦ k * y⁻¹ - c) ?_ ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      exact (hd (ha.trans_lt hy.1)).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hdd (ha.trans_lt hy.1)).hasDerivWithinAt
    · simpa only [interior_Icc] using hcurv
  have h₁ : 1 ∈ interior (Icc a b) := by
    rw [interior_Icc]
    exact ⟨ha₁, hb₁⟩
  have hstat : HasDerivAt f 0 1 := by
    simpa [f'] using (hd (y := 1) zero_lt_one)
  have hmin := hconv.isMinOn_of_rightDeriv_eq_zero h₁
    (hstat.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1))
  simpa [f, phi] using hmin hx

lemma phi_global_lower {x : ℝ} (hx₀ : 0 ≤ x) (hx₃ : x ≤ 3) :
    (x - 1)^2 / 6 ≤ phi x := by
  have h := quadraticGap_nonneg (a := 0) (b := 3) (k := 1) (c := 1 / 3)
    (x := x) le_rfl (by norm_num) (by norm_num) ⟨hx₀, hx₃⟩ (by
      intro y hy
      have h₃ : (1 / 3 : ℝ) ≤ y⁻¹ := by
        rw [← one_div y]
        exact one_div_le_one_div_of_le hy.1 hy.2.le
      simpa using sub_nonneg.mpr h₃)
  linarith

lemma phi_near_bounds {x : ℝ} (hx : |x - 1| ≤ 3 / 1000) :
    (x - 1)^2 / (2 * (1003 / 1000)) ≤ phi x ∧
      phi x ≤ (x - 1)^2 / (2 * (997 / 1000)) := by
  have hmem : x ∈ Icc (997 / 1000 : ℝ) (1003 / 1000) :=
    ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  constructor
  · have h := quadraticGap_nonneg (k := 1) (c := 1 / (1003 / 1000)) (x := x)
      (by norm_num) (by norm_num) (by norm_num) hmem (by
        intro y hy
        have hy₀ : 0 < y := lt_trans (by norm_num) hy.1
        have h₃ : 1 / (1003 / 1000 : ℝ) ≤ y⁻¹ := by
          rw [← one_div y]
          exact one_div_le_one_div_of_le hy₀ hy.2.le
        simpa using sub_nonneg.mpr h₃)
    rw [div_eq_mul_inv ((x - 1)^2)]
    norm_num at h ⊢
    linarith
  · have h := quadraticGap_nonneg (k := -1) (c := -(1 / (997 / 1000))) (x := x)
      (by norm_num) (by norm_num) (by norm_num) hmem (by
        intro y hy
        have h₃ : y⁻¹ ≤ 1 / (997 / 1000 : ℝ) := by
          rw [← one_div y]
          exact one_div_le_one_div_of_le (by norm_num) hy.1.le
        simpa using sub_nonneg.mpr (neg_le_neg h₃))
    rw [div_eq_mul_inv ((x - 1)^2)]
    norm_num at h ⊢
    linarith

end InfoTheory.Solutions.MrsGerberGeneral
