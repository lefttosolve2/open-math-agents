import OMAStatements.S_mse_1848039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1848039.main := by
  intro f hf h
  have hpos : ∀ x, 0 < x → 0 < f x := by
    intro x hx
    have h1 := h x hx.ne'
    by_contra hc
    push_neg at hc
    nlinarith
  have hneg : ∀ x, x < 0 → f x < 0 := by
    intro x hx
    have h1 := h x hx.ne
    by_contra hc
    push_neg at hc
    nlinarith
  have ht : Filter.Tendsto f (nhds 0) (nhds (f 0)) := hf.continuousAt.tendsto
  have h1 : 0 ≤ f 0 :=
    ge_of_tendsto (ht.mono_left nhdsWithin_le_nhds : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)))
      (eventually_nhdsWithin_of_forall fun x hx => (hpos x hx).le)
  have h2 : f 0 ≤ 0 :=
    le_of_tendsto (ht.mono_left nhdsWithin_le_nhds : Filter.Tendsto f (nhdsWithin 0 (Set.Iio 0)) (nhds (f 0)))
      (eventually_nhdsWithin_of_forall fun x hx => (hneg x hx).le)
  linarith
