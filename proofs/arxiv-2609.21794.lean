import OMAStatements.S_arxiv_2609_21794
import Mathlib

open MeasureTheory intervalIntegral Set

private lemma chordBound {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (hc : ConcaveOn ℝ (Icc 0 1) f) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a < b) :
    (b-a)*(f a + f b)/2 ≤ ∫ x in a..b, f x := by
  let m := (f b - f a)/(b-a)
  let c := f a - m*a
  have hd : b-a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hm : m * (b-a) = f b - f a := div_mul_cancel₀ _ hd
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => m*x+c) hab.le
    ((continuous_const.mul continuous_id |>.add continuous_const).intervalIntegrable _ _) (hf.intervalIntegrable _ _) (by
      intro x hx
      have hA : 0 ≤ (b-x)/(b-a) := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
      have hB : 0 ≤ (x-a)/(b-a) := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
      have H := hc.2 ha hb hA hB (by field_simp; ring)
      simp only [smul_eq_mul] at H
      have he : (b-x)/(b-a)*a + (x-a)/(b-a)*b = x := by field_simp; ring
      rw [he] at H
      apply le_trans (le_of_eq _) H
      change (f b - f a)/(b-a)*x + (f a - (f b - f a)/(b-a)*a) = _
      field_simp
      ring)
  rw [intervalIntegral.integral_add (f := fun x => m*x) (g := fun _ => c) ((continuous_const.mul continuous_id).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul] at h
  apply le_trans (le_of_eq _) h
  dsimp [c]
  linear_combination -(b-a)/2 * hm

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794.main := by
  intro f t hf hc ht hlt h0 h1
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.le, hlt.le⟩
  have hl := chordBound hf hc (by simp : (0:ℝ) ∈ Icc 0 1) ht' ht
  have hr := chordBound hf hc ht' (by simp : (1:ℝ) ∈ Icc 0 1) hlt
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 t) (hf.intervalIntegrable t 1)]
  nlinarith [mul_nonneg ht.le h0, mul_nonneg (sub_nonneg.mpr hlt.le) h1]
