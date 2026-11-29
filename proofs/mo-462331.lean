import OMAStatements.S_mo_462331
import Mathlib

/-!
# MO 462331: J1 convergence cannot erase a jump

AI-assisted (Claude). Credit: @timlantin.
Source: https://mathoverflow.net/questions/462331

Proof idea: take the times `lam n t`, which tend to `t` by the uniform
convergence of the time changes. If `fs n` were continuous at `lam n t` for
infinitely many `n`, then `fs n ∘ lam n` would be continuous at `t` for those
`n`, and the uniform limit `f` would be continuous at `t`, contradicting the
jump. The cadlag hypotheses are not needed.
-/

namespace OMA.P462331

/-- A uniform limit is continuous at a point where frequently many approximants are. -/
theorem continuousAt_of_frequently {α : Type*} [TopologicalSpace α]
    (F : ℕ → α → ℝ) (f : α → ℝ) (x : α)
    (hF : TendstoUniformly F f Filter.atTop)
    (hfreq : ∃ᶠ n in Filter.atTop, ContinuousAt (F n) x) :
    ContinuousAt f x := by
  apply continuousAt_of_locally_uniform_approx_of_continuousAt
  intro u hu
  obtain ⟨n, hn, hc⟩ := ((hF u hu).and_frequently hfreq).exists
  exact ⟨Set.univ, Filter.univ_mem, F n, hc, fun y _ => hn y⟩

end OMA.P462331

theorem OMA.solution : type_of% @OMA.S_mo_462331.main := by
  intro T _ f fs _ _ lam _ hF hlam t ht
  have ht' : ¬ ContinuousAt f t := ht
  refine ⟨fun n => lam n t, ?_, ?_⟩
  · rw [tendsto_subtype_rng]
    exact hlam.tendsto_at t
  · by_contra hcon
    have hfreq : ∃ᶠ n in Filter.atTop, ContinuousAt (fs n) (lam n t) := by
      refine (Filter.not_eventually.mp hcon).mono ?_
      intro n hn
      by_contra h
      exact hn h
    apply ht'
    refine OMA.P462331.continuousAt_of_frequently (fun n s => fs n (lam n s)) f t hF ?_
    refine hfreq.mono ?_
    intro n hc
    exact ContinuousAt.comp (g := fs n) hc (lam n).continuous.continuousAt
