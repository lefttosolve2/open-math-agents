import OMAStatements.S_mo_266357
import Mathlib

namespace OMA.Aux266357

open OMA.S_mo_266357 Filter Topology

theorem U (s a b c d : ℝ) (hs : 1 < s) (hdet : a * d = b * c)
    (h : (s - a) ^ 2 + b ^ 2 + c ^ 2 + (1 - d) ^ 2 ≤ 1) : a = s ∧ d = 0 := by
  have hd : 0 ≤ d := by
    nlinarith only [h, sq_nonneg (s - a), sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hp := mul_nonneg (sub_nonneg.mpr hs.le) hd
  have hz : (s - 1) * d = 0 := by
    nlinarith only [h, hdet, hp, sq_nonneg (a + d - s), sq_nonneg (b - c)]
  have hdz : d = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs.ne')
  subst d
  have ha : (s - a) ^ 2 = 0 := by
    nlinarith only [h, sq_nonneg (s - a), sq_nonneg b, sq_nonneg c]
  exact ⟨(sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ha)).symm, rfl⟩

theorem lim_eq (G g : ℝ → ℝ) (hG : ContinuousAt G 0) (hg : ContinuousAt g 0)
    (h : ∀ t : ℝ, 0 < t → G t = g t) : G 0 = g 0 := by
  have h1 : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) := hG.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  have hev : g =ᶠ[𝓝[>] (0 : ℝ)] G := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h t ht).symm
  exact tendsto_nhds_unique h1 (h2.congr' hev)

noncomputable def g1 (t : ℝ) : Mat := 1 + t • Matrix.diagonal ![1, 0]
noncomputable def g2 (t : ℝ) : Mat := 1 + t • Matrix.diagonal ![0, 1]

end OMA.Aux266357

open OMA.S_mo_266357 OMA.Aux266357 in
theorem OMA.solution : type_of% @OMA.S_mo_266357.main := by
  intro F hF hdiff
  have hG (g : ℝ → Mat) (hg : Continuous g) (h0 : g 0 = 1) :
      ContinuousAt (fun t => F (g t) 1 1) 0 :=
    (continuous_apply_apply (1 : Fin 2) (1 : Fin 2)).continuousAt.comp
      ((show ContinuousAt F (g 0) by rw [h0]; exact hdiff.continuousAt).comp hg.continuousAt)
  have v1 t (ht : 0 < t) : F (g1 t) 1 1 = 0 := by
    have hd := (hF (g1 t)).1
    rw [Matrix.det_fin_two] at hd
    have hcomp := (hF (g1 t)).2 (Matrix.diagonal ![1 + t, 0]) (by simp)
    simp [errorSq, g1] at hcomp
    exact (U (1 + t) (F (g1 t) 0 0) (F (g1 t) 0 1) (F (g1 t) 1 0) _
      (by linarith) (by linarith) (by simpa only [g1] using hcomp)).2
  have v2 t (ht : 0 < t) : F (g2 t) 1 1 = 1 + t := by
    have hd := (hF (g2 t)).1
    rw [Matrix.det_fin_two] at hd
    have hcomp := (hF (g2 t)).2 (Matrix.diagonal ![0, 1 + t]) (by simp)
    simp [errorSq, g2] at hcomp
    exact (U (1 + t) _ (F (g2 t) 0 1) (F (g2 t) 1 0) (F (g2 t) 0 0)
      (by linarith) (by linarith) (by simp only [g2]; linarith only [hcomp])).1
  have e1 := lim_eq _ _ (hG g1 (continuous_const.add (continuous_id.smul continuous_const))
    (by simp [g1])) continuousAt_const v1
  have e2 := lim_eq _ _ (hG g2 (continuous_const.add (continuous_id.smul continuous_const))
    (by simp [g2])) (continuous_const.add continuous_id).continuousAt v2
  simp [g1] at e1
  simp [g2] at e2
  linarith
