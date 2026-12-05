import OMAStatements.S_mo_266357
import Mathlib

open OMA.S_mo_266357 Filter Topology

private lemma unique_diag (a b x y z w : ℝ) (hb : 0 < b) (hab : b < a)
    (hd : x * w - y * z = 0)
    (he : (a-x)^2 + y^2 + z^2 + (b-w)^2 ≤ b^2) : x = a ∧ w = 0 := by
  have hw : 0 ≤ w := by
    by_contra hn
    have hw' : w < 0 := lt_of_not_ge hn
    nlinarith [sq_nonneg (a-x), sq_nonneg y, sq_nonneg z, sq_nonneg w, mul_neg_of_pos_of_neg hb hw']
  have hw0 : w = 0 := by
    have hs := sq_nonneg (x+w-a)
    have ht := sq_nonneg (y-z)
    have hp : 0 ≤ (a-b)*w := mul_nonneg (by linarith) hw
    have hz : (a-b)*w ≤ 0 := by nlinarith
    have : (a-b)*w = 0 := le_antisymm hz hp
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  constructor
  · subst w
    have : (a-x)^2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (a-x)]
    nlinarith
  · exact hw0

private def path (t : ℝ) : Mat := !![1+t, 0; 0, 1-t]

private lemma path_zero : path 0 = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [path]

theorem OMA.solution : type_of% @OMA.S_mo_266357.main := by
  intro F hF hdiff
  have hp : ContinuousAt path 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [path] <;> fun_prop
  have hc : ContinuousAt (fun t => F (path t) 0 0) 0 := by
    have h := hdiff.continuousAt
    rw [← path_zero] at h
    have hh : ContinuousAt (fun t => F (path t)) 0 := h.comp hp
    exact (continuous_apply 0).continuousAt.comp ((continuous_apply 0).continuousAt.comp hh)
  have pos : ∀ t : ℝ, 0 < t → t < 1 → F (path t) 0 0 = 1+t := by
    intro t ht ht1
    obtain ⟨hd, hm⟩ := hF (path t)
    have he := hm (!![1+t, 0; 0, 0]) (by simp [Matrix.det_fin_two])
    simp [errorSq, path, Matrix.det_fin_two] at hd he
    exact (unique_diag (1+t) (1-t) _ _ _ _ (by linarith) (by linarith) hd he).1
  have neg : ∀ t : ℝ, -1 < t → t < 0 → F (path t) 0 0 = 0 := by
    intro t ht ht0
    obtain ⟨hd, hm⟩ := hF (path t)
    have he := hm (!![0, 0; 0, 1-t]) (by simp [Matrix.det_fin_two])
    simp [errorSq, path, Matrix.det_fin_two] at hd he
    unfold path
    apply (unique_diag (1-t) (1+t) (F !![1+t,0;0,1-t] 1 1)
      (F !![1+t,0;0,1-t] 1 0) (F !![1+t,0;0,1-t] 0 1) (F !![1+t,0;0,1-t] 0 0)
      (by linarith) (by linarith) (by nlinarith) (by nlinarith)).2
  have hr : Tendsto (fun t => F (path t) 0 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have he : (fun t : ℝ => 1+t) =ᶠ[𝓝[>] (0 : ℝ)] (fun t => F (path t) 0 0) := by
      filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
      exact (pos t ht ht1).symm
    apply Filter.Tendsto.congr' he
    have h : ContinuousAt (fun t : ℝ => 1+t) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun t => F (path t) 0 0) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    apply Filter.EventuallyEq.tendsto
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0) (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with t ht ht1
    exact neg t ht1 ht
  have h1 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hr
  have h0 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hl
  linarith
