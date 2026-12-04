import OMAStatements.S_mo_403021
import Mathlib

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C hb hlim
  have hb' : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ C := ae_all_iff.mpr hb
  filter_upwards [hb', hlim] with x hx hl
  exact le_of_tendsto (hl.abs) (Eventually.of_forall hx)
