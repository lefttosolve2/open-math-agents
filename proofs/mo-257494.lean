import OMAStatements.S_mo_257494
import Mathlib

open OMA.S_mo_257494 Filter Topology

theorem F_neg (x : ℝ) (hx : x < 0) : F x = 0 := by
  unfold F
  have : ∀ v : ℝ, (if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) = 0 := by
    intro v
    rw [if_neg (by linarith)]
  simp only [this, intervalIntegral.integral_zero]

theorem F_pos (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 3 / 4) : F x = (3 / 4 - x) ^ 2 / 2 := by
  unfold F
  have e : ∀ v : ℝ, (if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) =
      max (v - (1 / 4 + x)) 0 := by
    intro v
    rw [if_pos (by linarith)]
    ring_nf
  simp only [e]
  have hc : Continuous fun v : ℝ => max (v - (1 / 4 + x)) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 4 + x)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have i1 : ∫ v in (0:ℝ)..(1 / 4 + x), max (v - (1 / 4 + x)) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro v hv
      rw [Set.uIcc_of_le (by linarith)] at hv
      simp only
      rw [max_eq_right (by linarith [hv.2])]
  have i2 : ∫ v in (1 / 4 + x)..1, max (v - (1 / 4 + x)) 0 =
      ∫ v in (1 / 4 + x)..1, (v - (1 / 4 + x)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    simp only
    rw [max_eq_left (by linarith [hv.1])]
  rw [i1, i2, zero_add, intervalIntegral.integral_comp_sub_right (fun v => v), integral_id]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  refine ⟨F_neg, F_pos, ?_⟩
  intro hc
  have h1 : Tendsto F (𝓝[<] 0) (𝓝 (F 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto F (𝓝[<] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (F_neg x hx).symm
  have := tendsto_nhds_unique h1 h2
  rw [F_pos 0 le_rfl (by norm_num)] at this
  norm_num at this
