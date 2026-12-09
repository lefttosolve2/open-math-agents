import OMAStatements.S_mo_146421
import Mathlib

open OMA.S_mo_146421

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_146421.main := by
  intro μ hμ Ω _ P _ C Z hC hZ hC0 hstep hconv g hg hg1
  have key : ∀ n (f : S → ENNReal),
      ∫⁻ ω, f (C n ω) ∂P = ((step μ)^[n] f) (1, 1) := by
    intro n
    induction n with
    | zero =>
      intro f
      rw [Function.iterate_zero, id, lintegral_congr_ae (hC0.mono fun ω h => by rw [h])]
      simp
    | succ n ih =>
      intro f
      rw [hstep n f, ih (step μ f), Function.iterate_succ_apply]
  have hfun : (fun n => ((step μ)^[n] (g ∘ frac)) (1, 1)) =
      fun n => ∫⁻ ω, (g ∘ frac) (C n ω) ∂P := by
    funext n
    exact (key n _).symm
  rw [hfun]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
    (fun n => Filter.Eventually.of_forall (fun ω => hg1 _)) (by simp) ?_
  · exact (measurable_of_countable (g ∘ frac)).comp (hC n)
  · exact hconv.mono (fun ω h => (hg.tendsto _).comp h)
