import OMAStatements.S_mse_2424288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2424288.main := by
  intro a c hc ha hs
  have hev : ∀ᶠ n in Filter.atTop, 1 / a n < 1 / (2 * c) :=
    hs.tendsto_atTop_zero.eventually (gt_mem_nhds (one_div_pos.mpr (by linarith)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have key : ∀ n, 1 / (a (n + N) - c) ≤ 2 * (1 / a (n + N)) := by
    intro n
    have h1 := hN (n + N) (by omega)
    have hpos : 0 < a (n + N) := by linarith [ha (n + N)]
    have h2c : 2 * c < a (n + N) := (one_div_lt_one_div hpos (by linarith)).mp h1
    rw [show 2 * (1 / a (n + N)) = 1 / (a (n + N) / 2) by rw [one_div_div]; ring]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hs2 : Summable (fun n => 2 * (1 / a (n + N))) := ((summable_nat_add_iff N).mpr hs).mul_left 2
  exact (summable_nat_add_iff N).mp
    (Summable.of_nonneg_of_le (fun n => le_of_lt (one_div_pos.mpr (sub_pos.mpr (ha (n + N))))) key hs2)
