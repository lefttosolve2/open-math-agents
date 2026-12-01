import OMAReductions.R_oeis_a245769_R1
import Mathlib

open Filter Topology OMA.S_oeis_a245769

private noncomputable def bb (n : ℕ) : ℝ := Real.log ((a n : ℚ) : ℝ)

theorem OMA.solution : OMA.R_oeis_a245769_R1.H1 := by
  intro hr hpos
  have hL : (0:ℝ) < 3 + 2 * Real.sqrt 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
  have hlog : Tendsto (fun n => Real.log (ratio n)) atTop (𝓝 (Real.log (3 + 2 * Real.sqrt 2))) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hr
  have hu : Tendsto (fun i => bb (i + 1 + N) - bb (i + N)) atTop
      (𝓝 (Real.log (3 + 2 * Real.sqrt 2))) := by
    have := hlog.comp (tendsto_add_atTop_nat N)
    refine this.congr fun i => ?_
    have h1 := hN (i + N) (by omega)
    have h2 := hN (i + N + 1) (by omega)
    simp only [Function.comp, ratio, bb]
    rw [Real.log_div h2.ne' h1.ne', show i + 1 + N = i + N + 1 by ring]
  have hsum : ∀ n, ∑ i ∈ Finset.range n, (bb (i + 1 + N) - bb (i + N)) = bb (n + N) - bb N := by
    intro n
    have := Finset.sum_range_sub (fun i => bb (i + N)) n
    simpa using this
  have hg : Tendsto (fun n : ℕ => bb (n + N) / n) atTop (𝓝 (Real.log (3 + 2 * Real.sqrt 2))) := by
    have h0 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * bb N) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (bb N)
    have := hu.cesaro.add h0
    simp only [hsum, add_zero] at this
    exact this.congr fun n => by rw [div_eq_inv_mul]; ring
  have hh : Tendsto (fun m : ℕ => bb m / m) atTop (𝓝 (Real.log (3 + 2 * Real.sqrt 2))) := by
    rw [← tendsto_add_atTop_iff_nat N]
    have := hg.mul (tendsto_natCast_div_add_atTop (N:ℝ))
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnN : (n:ℝ) + N ≠ 0 := by positivity
    push_cast
    field_simp
  have hF : Tendsto (fun m : ℕ => bb (m + 1) / ((m:ℝ) + 1) - bb m / m) atTop (𝓝 0) := by
    have h1 := hh.comp (tendsto_add_atTop_nat 1)
    have := h1.sub hh
    rw [sub_self] at this
    refine this.congr fun m => ?_
    simp [Function.comp]
  have hE := (Real.continuous_exp.tendsto 0).comp hF
  rw [Real.exp_zero] at hE
  refine hE.congr' ?_
  filter_upwards [eventually_ge_atTop (N + 1)] with m hm
  have h1 := hN m (by omega)
  have h2 := hN (m + 1) (by omega)
  simp only [Function.comp, rootRatio]
  rw [Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h1, ← Real.exp_sub]
  congr 1
  simp only [bb]
  ring
