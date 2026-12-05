import OMAStatements.S_mo_403021
import Mathlib

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω inst μ f g C hbound hlim
  have hbound' : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ C :=
    (ae_all_iff).2 hbound
  filter_upwards [hbound', hlim] with x hx hxt
  have habs : Tendsto (fun n => |f n x|) atTop (𝓝 |g x|) := by
    simpa only [Function.comp_def] using
      (continuous_abs.tendsto (g x)).comp hxt
  exact le_of_tendsto habs (Filter.Eventually.of_forall (fun n => hx n))
