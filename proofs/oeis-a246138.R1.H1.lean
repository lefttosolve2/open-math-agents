import OMAReductions.R_oeis_a246138_R1
import Mathlib

open OMA.S_oeis_a246138 Filter Topology

theorem rootRatio_of_ratio_aux (b : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (hpos : ∀ᶠ n in atTop, 0 < b n)
    (h : Tendsto (fun n : ℕ => b (n + 1) / b n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => b (n + 1) ^ (1 / ((n : ℝ) + 1)) / b n ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  have hu : Tendsto (fun n : ℕ => Real.log (b (n + 1)) - Real.log (b n)) atTop
      (𝓝 (Real.log L)) := by
    refine (h.log hL.ne').congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact Real.log_div (hN (n + 1) (by omega)).ne' (hN n hn).ne'
  have hc := hu.cesaro
  have hc' : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * (Real.log (b n) - Real.log (b 0))) atTop
      (𝓝 (Real.log L)) := by
    refine hc.congr (fun n => ?_)
    rw [Finset.sum_range_sub (fun i => Real.log (b i)) n]
  have hz : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * Real.log (b 0)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log (b 0))
  have hg : Tendsto (fun n : ℕ => Real.log (b n) / (n : ℝ)) atTop (𝓝 (Real.log L)) := by
    have := hc'.add hz
    rw [add_zero] at this
    refine this.congr (fun n => ?_)
    rw [div_eq_inv_mul]; ring
  have hg1 : Tendsto (fun n : ℕ => Real.log (b (n + 1)) / ((n : ℝ) + 1)) atTop
      (𝓝 (Real.log L)) := by
    have := hg.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp [Function.comp_def]
  have hd := hg1.sub hg
  rw [sub_self] at hd
  have he := (Real.continuous_exp.tendsto 0).comp hd
  rw [Real.exp_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [Function.comp_def]
  rw [Real.rpow_def_of_pos (hN (n + 1) (by omega)), Real.rpow_def_of_pos (hN n hn),
    ← Real.exp_sub]
  congr 1
  ring

theorem OMA.solution : OMA.R_oeis_a246138_R1.H1 := by
  intro h hpos
  exact rootRatio_of_ratio_aux a 9 (by norm_num) hpos h
