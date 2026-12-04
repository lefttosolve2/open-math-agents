import OMAReductions.R_Erdos454_erdos_454_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos454_erdos_454_R2.H1 := by
  unfold OMA.R_Erdos454_erdos_454_R2.H1
  intro h
  rw [ENat.eq_top_iff_forall_ge]
  intro M
  refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N => ?_)
  obtain ⟨n, hn, hle⟩ := h M N
  refine ⟨n, hn, ?_⟩
  have h2 : M ≤ Erdos454.f n - 2 * n.nth Prime := by omega
  try dsimp only
  exact_mod_cast h2
