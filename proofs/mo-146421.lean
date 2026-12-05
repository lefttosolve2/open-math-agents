import OMAStatements.S_mo_146421
import Mathlib
open OMA.S_mo_146421 MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_146421.main := by
  intro μ hμ Ω m P hp C Z hC hZ h0 hstep hlim g hg hbound
  have hrec : ∀ n (f : S → ENNReal), (∫⁻ ω, f (C n ω) ∂P) = ((step μ)^[n] f) (1,1) := by
    intro n
    induction n with
    | zero =>
      intro f
      calc
        _ = ∫⁻ _ : Ω, f (1,1) ∂P := lintegral_congr_ae (h0.mono fun ω h => congrArg f h)
        _ = _ := by simp
    | succ n ih =>
      intro f
      rw [hstep, ih, Function.iterate_succ_apply]
  simp_rw [← hrec]
  apply tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ENNReal))
  · intro n
    exact (measurable_of_countable (f := g ∘ frac)).comp (hC n)
  · intro n
    exact Filter.Eventually.of_forall fun ω => hbound _
  · simp
  · exact hlim.mono fun ω h => (hg.tendsto _).comp h
