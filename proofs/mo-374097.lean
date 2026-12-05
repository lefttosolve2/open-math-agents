import OMAStatements.S_mo_374097
import Mathlib
open OMA.S_mo_374097
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_374097.main := by
  intro n hn
  let sq : C(E n, ℝ) := ⟨fun v => inner ℝ v v, continuous_id.inner continuous_id⟩
  let P : Emb n → Metric := fun e => {
    coeff := fun x => inner ℝ (deriv e.f x) (deriv e.f x)
    smooth := by
      have hd : ContDiff ℝ ∞ (deriv e.f) := by
        simpa using e.smooth.deriv'
      exact ContDiff.inner ℝ hd hd
    pos := fun x => real_inner_self_pos.mpr (e.regular x) }
  refine ⟨P, continuous_induced_rng.mpr ?_, fun _ _ => rfl⟩
  have h : Continuous (jet (n := n)) := continuous_induced_dom
  exact (ContinuousMap.continuous_postcomp sq).comp (continuous_snd.comp h)
