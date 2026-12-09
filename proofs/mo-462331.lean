import OMAStatements.S_mo_462331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462331.main := by
  intro T hT f fs hf hfs lam hmono hconv htime t hjump
  have hbad : ∀ᶠ n in Filter.atTop, ¬ ContinuousAt (fun s => fs n (lam n s)) t := by
    by_contra hn
    have hfreq : ∃ᶠ n in Filter.atTop, ContinuousAt (fun s => fs n (lam n s)) t := by
      simpa only [Filter.not_eventually, not_not] using hn
    apply hjump
    apply continuousAt_of_locally_uniform_approx_of_continuousAt
    intro U hU
    obtain ⟨n, hncont, hnclose⟩ := (hfreq.and_eventually (hconv U hU)).exists
    exact ⟨Set.univ, Filter.univ_mem, (fun s => fs n (lam n s)), hncont,
      fun y _ => hnclose y⟩
  refine ⟨fun n => lam n t, ?_, ?_⟩
  · exact (tendsto_subtype_rng).2 (htime.tendsto_at t)
  · filter_upwards [hbad] with n hn
    intro hcont
    apply hn
    exact hcont.comp (lam n).continuous.continuousAt
