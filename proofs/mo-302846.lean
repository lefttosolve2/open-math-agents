import OMAStatements.S_mo_302846
import Mathlib

open OMA.S_mo_302846 MeasureTheory Set Metric Filter
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    unfold functional
    rw [integral_congr_ae (huv.mono fun _ h => congrArg abs h)]
  · intro u z
    unfold functional
    rw [show (fun x => |u (x - z)|) = (fun x => |u (x + -z)|) by simp [sub_eq_add_neg],
      integral_add_right_eq_self (fun x => |u x|) (-z)]
  · rintro ⟨f, hfm, hf⟩
    have hbase := hf (fun _ => 0) contDiff_const (by simp [HasCompactSupport, tsupport])
    have hf0 : f (0, 0) = 0 := by
      have he : (0 : ℝ≥0∞) = f (0, 0) * volume (univ : Set ℝ) := by
        simpa [functional] using hbase
      exact (mul_eq_zero.mp he.symm).resolve_right (by simp)
    let a : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let b : ContDiffBump (3 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let u := a.normed volume
    let v := b.normed volume
    have hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u := a.contDiff_normed
    have hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v := b.contDiff_normed
    have hcu : HasCompactSupport u := a.hasCompactSupport_normed
    have hcv : HasCompactSupport v := b.hasCompactSupport_normed
    have hd : Disjoint (tsupport u) (tsupport v) := by
      rw [a.tsupport_normed_eq, b.tsupport_normed_eq]
      refine disjoint_left.mpr fun x hx hy => ?_
      have h₁ : |x| ≤ 1 := by simpa [a, Real.dist_eq] using (mem_closedBall.mp hx)
      have h₂ : |x - 3| ≤ 1 := by simpa [b, Real.dist_eq] using (mem_closedBall.mp hy)
      have := (abs_le.mp h₁).2
      have := (abs_le.mp h₂).1
      linarith
    let I : (ℝ → ℝ) → ℝ≥0∞ := fun w => ∫⁻ x, f (w x, deriv w x)
    have hadd : I (u + v) = I u + I v := by
      unfold I
      have hm : Measurable (fun x => f (u x, deriv u x)) :=
        hfm.comp (hu.continuous.measurable.prodMk (hu.continuous_deriv (by simp)).measurable)
      rw [← lintegral_add_left hm]
      apply lintegral_congr
      intro x
      rw [Pi.add_apply, deriv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
      by_cases hx : x ∈ tsupport u
      · have hy : x ∉ tsupport v := fun hy => disjoint_left.mp hd hx hy
        rw [image_eq_zero_of_notMem_tsupport hy, deriv_of_notMem_tsupport hy, hf0, add_zero, add_zero, add_zero]
      · rw [image_eq_zero_of_notMem_tsupport hx, deriv_of_notMem_tsupport hx, hf0, zero_add, zero_add, zero_add]
    have hu1 : functional u = 1 := by
      simp only [functional, u, abs_of_nonneg (a.nonneg_normed _)]
      rw [a.integral_normed]
      norm_num
    have hv1 : functional v = 1 := by
      simp only [functional, v, abs_of_nonneg (b.nonneg_normed _)]
      rw [b.integral_normed]
      norm_num
    have huv4 : functional (u + v) = 4 := by
      have hnon (x : ℝ) : 0 ≤ (u + v) x := add_nonneg (a.nonneg_normed x) (b.nonneg_normed x)
      simp only [functional, abs_of_nonneg (hnon _)]
      simp only [u, v, Pi.add_apply]
      rw [integral_add a.integrable_normed b.integrable_normed, a.integral_normed, b.integral_normed]
      norm_num
    dsimp only [I] at hadd
    rw [← hf u hu hcu, ← hf v hv hcv, ← hf (u + v) (hu.add hv) (hcu.add hcv),
      hu1, hv1, huv4] at hadd
    norm_num at hadd
