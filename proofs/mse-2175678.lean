import OMAStatements.S_mse_2175678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2175678.main := by
  intro a hpos hS hsum
  have h0 := hsum.tendsto_atTop_zero
  have hev : ∀ᶠ n in Filter.atTop, a n / (a n + 1) < 1 / 2 :=
    h0.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hb : ∀ n, a (n + N) ≤ 2 * (a (n + N) / (a (n + N) + 1)) := by
    intro n
    have h1 := hN (n + N) (by omega)
    have hp := hpos (n + N)
    rw [div_lt_iff₀ (by linarith)] at h1
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith [mul_pos hp (show 0 < 1 - a (n + N) by linarith)]
  have hs2 : Summable (fun n => 2 * (a (n + N) / (a (n + N) + 1))) :=
    ((summable_nat_add_iff N).mpr hsum).mul_left 2
  have hsa : Summable (fun n => a (n + N)) :=
    Summable.of_nonneg_of_le (fun n => (hpos _).le) hb hs2
  have hs : Summable a := (summable_nat_add_iff N).mp hsa
  exact not_tendsto_atTop_of_tendsto_nhds hs.hasSum.tendsto_sum_nat hS
