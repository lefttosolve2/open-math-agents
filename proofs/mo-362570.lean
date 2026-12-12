import OMAStatements.S_mo_362570
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_362570.main := by
  intro Ω m P _ F U hu law
  classical
  let X := fun (x t : ℝ) (ω : Ω) => x + if U ω = x then max (t - 1) 0 else 0
  have he (x : ℝ) : ∀ᵐ ω ∂P, ∀ t, X x t ω = x := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hn : ∀ᵐ ω ∂P, U ω ≠ x := by
      rw [ae_iff]
      simp only [not_not]
      rw [law.measure_eq (p := fun y => y = x) (measurableSet_singleton _)]
      exact measure_singleton _
    filter_upwards [hn] with ω hω
    simp [X, hω]
  refine ⟨X, ?_, ?_, ?_, he, ?_, ?_⟩
  · intro x t
    by_cases h : 1 ≤ t
    · have hU : Measurable[F t] U := hu.mono (F.mono h) le_rfl
      exact measurable_const.add (Measurable.ite (hU (measurableSet_singleton x))
        measurable_const measurable_const)
    · have h0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge h))
      simpa only [X, h0, ite_self, add_zero] using
        (measurable_const (a := x) : Measurable[F t] (fun _ : Ω => x))
  · intro x ω
    by_cases h : U ω = x <;> simp only [X, h, ↓reduceIte] <;> fun_prop
  · intro x ω
    norm_num [X]
  · intro x h hn
    filter_upwards [he (x + h), he x] with ω ha hb
    intro t
    rw [ha t, hb t, add_sub_cancel_left, div_self hn]
  · intro ω t ht hd
    have hc : ContinuousAt (fun x => X x t ω - x) (U ω) :=
      hd.continuousAt.sub continuousAt_id
    obtain ⟨δ, hp, hb⟩ := Metric.continuousAt_iff.mp hc (t - 1) (by linarith)
    have h := hb (show dist (U ω + δ / 2) (U ω) < δ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith : 0 < δ / 2)]
      linarith)
    have ne : U ω ≠ U ω + δ / 2 := by linarith
    simp only [X, if_neg ne, if_true, max_eq_left (sub_nonneg.mpr ht.le),
      add_zero, sub_self, add_sub_cancel_left, Real.dist_eq, abs_lt] at h
    linarith
