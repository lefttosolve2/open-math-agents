import OMAStatements.S_mo_182279
import Mathlib

/-!
Take a countable dense subset `D` of the separable space. For each `v ∈ D` the functional vanishes
at `v` for almost every `t`; countably many null sets give one null set outside of which `L t`
vanishes on all of `D`, hence everywhere by continuity.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_182279.main := by
  intro V _ _ _ Ω _ μ L h
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
  have h1 : ∀ᵐ t ∂μ, ∀ v ∈ D, L t v = 0 := (ae_ball_iff hDc).mpr fun v _ => h v
  filter_upwards [h1] with t ht
  have h2 : (fun v => L t v) = fun _ => (0 : ℝ) :=
    Continuous.ext_on hDd (L t).continuous continuous_const (fun v hv => ht v hv)
  intro v
  exact congrFun h2 v
