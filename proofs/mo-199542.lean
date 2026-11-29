import OMAStatements.S_mo_199542
import Mathlib

open MeasureTheory Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_199542.main := by
  intro f hanti hrange hint ε hε
  set F : ℝ → ℝ := fun b => ∫ y in (0 : ℝ)..b, f y with hF
  have hlim : Tendsto F atTop (𝓝 (∫ y in Set.Ioi 0, f y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) tendsto_id
  have hdiff : Tendsto (fun x => F x - F (x / 2)) atTop
      (𝓝 ((∫ y in Set.Ioi 0, f y) - ∫ y in Set.Ioi 0, f y)) :=
    hlim.sub (hlim.comp hhalf)
  rw [sub_self] at hdiff
  have hev := (hdiff.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by linarith)))
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 hev
  set X0 := max X1 1 with hX0
  have hX0pos : 0 < X0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfX0 : 0 < f X0 := by
    have h1 := hanti (show X0 ∈ Set.Ioi (0:ℝ) from hX0pos)
      (show X0 + 1 ∈ Set.Ioi (0:ℝ) by simp; linarith) (by linarith)
    have h2 := (hrange (X0 + 1) (by linarith)).1
    linarith
  refine ⟨1 / f X0, fun t ht x hx hfx => ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hxX0 : X0 ≤ x := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have h1 := hanti (show x ∈ Set.Ioi (0:ℝ) from hx) (show X0 ∈ Set.Ioi (0:ℝ) from hX0pos) hlt
    rw [hfx] at h1
    have : 1 / t ≤ f X0 := by
      rw [div_le_iff₀ htpos]
      have := (div_le_iff₀ hfX0).1 ht
      linarith
    linarith
  have hxpos : 0 < x := hx
  -- lower bound for the integral over [x/2, x]
  have hII : IntervalIntegrable f volume (x / 2) x := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
    exact hint.mono_set (fun y hy => by simp at hy ⊢; linarith [hy.1])
  have hmono : ∫ y in (x / 2)..x, f x ≤ ∫ y in (x / 2)..x, f y := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hII
    intro y hy
    rcases eq_or_lt_of_le hy.2 with h | h
    · rw [h]
    · exact le_of_lt (hanti (show y ∈ Set.Ioi (0:ℝ) by simp; linarith [hy.1])
        (show x ∈ Set.Ioi (0:ℝ) from hx) h)
  have hsplit : F x - F (x / 2) = ∫ y in (x / 2)..x, f y := by
    simp only [hF]
    rw [intervalIntegral.integral_interval_sub_left]
    · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      exact hint.mono_set (fun y hy => by simp at hy ⊢; linarith [hy.1])
    · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      exact hint.mono_set (fun y hy => by simp at hy ⊢; linarith [hy.1])
  have hsmall := hX1 x (le_trans (le_max_left _ _) hxX0)
  rw [hsplit] at hsmall
  rw [intervalIntegral.integral_const, smul_eq_mul, hfx] at hmono
  have : x * (1 / t) < ε := by nlinarith
  rw [mul_one_div, div_lt_iff₀ htpos] at this
  linarith
