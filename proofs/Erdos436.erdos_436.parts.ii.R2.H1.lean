import OMAReductions.R_Erdos436_erdos_436_parts_ii_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos436_erdos_436_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos436_erdos_436_parts_ii_R2.H1
  intro h k hk hodd
  obtain ⟨N, hN⟩ := h k hk hodd
  have hle : Erdos436.runLimsup k 3 ≤ (N : ℕ∞) := by
    unfold Erdos436.runLimsup
    refine Filter.limsup_le_of_le ?_ (Filter.eventually_inf_principal.mpr hN)
    isBoundedDefault
  exact lt_of_le_of_lt hle (ENat.coe_lt_top N)
