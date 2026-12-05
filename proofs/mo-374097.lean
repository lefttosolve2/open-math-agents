import OMAStatements.S_mo_374097
import Mathlib

/-!
The map sends an embedding to the metric with coefficient the squared norm of its derivative.
It is smooth and positive since the derivative never vanishes, and it is continuous because
evaluation of continuous maps on the locally compact line is jointly continuous.
-/

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_374097.main := by
  intro n _
  have hd : ∀ e : OMA.S_mo_374097.Emb n, ContDiff ℝ ∞ (deriv e.f) := fun e =>
    (contDiff_infty_iff_deriv.1 e.smooth).2
  refine ⟨fun e => ⟨fun x => inner ℝ (deriv e.f x) (deriv e.f x), (hd e).inner ℝ (hd e),
    fun x => real_inner_self_pos.2 (e.regular x)⟩, ?_, fun e x => rfl⟩
  refine continuous_induced_rng.2 ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h0 : Continuous (OMA.S_mo_374097.jet (n := n)) := continuous_induced_dom
  have h1 : Continuous fun p : OMA.S_mo_374097.Emb n × ℝ => (OMA.S_mo_374097.jet p.1).2 p.2 :=
    continuous_eval.comp (((continuous_snd.comp h0).comp continuous_fst).prodMk continuous_snd)
  exact h1.inner h1
