import OMAStatements.S_mo_403021
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C hb hlim
  have hall : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ C := MeasureTheory.ae_all_iff.mpr hb
  filter_upwards [hall, hlim] with x hx hl
  exact le_of_tendsto' hl.abs hx
