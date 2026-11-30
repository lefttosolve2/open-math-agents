import OMAStatements.S_mo_474741
import Mathlib

namespace OMA.P_mo_474741

open Filter
open scoped Topology

abbrev V (n : ℕ) := Fin n → ℝ

/-- The counterexample in dimension one: `f (x, y, z) = x ^ 2`. -/
def F : V 1 × V 1 × V 1 → V 1 := fun p _ => (p.1 0) ^ 2

lemma F_analytic : AnalyticAt ℝ F 0 := by
  unfold F
  rw [analyticAt_pi_iff]
  intro i
  have h1 : AnalyticAt ℝ (fun p : V 1 × V 1 × V 1 => p.1 0) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (V 1) (V 1 × V 1))).analyticAt 0
  exact h1.pow 2

lemma F_deriv : fderiv ℝ (fun x : V 1 => F (x, 0, 0)) 0 = 0 := by
  have h0 : HasFDerivAt (fun x : V 1 => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) (0 : V 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : V 1 => (x 0) ^ 2) (0 : V 1 →L[ℝ] ℝ) (0 : V 1) := by
    have := h0.pow 2
    simpa using this
  have h2 : HasFDerivAt (fun x : V 1 => F (x, 0, 0)) (0 : V 1 →L[ℝ] V 1) (0 : V 1) := by
    rw [hasFDerivAt_pi']
    intro i
    simpa [F] using h1
  exact h2.fderiv

end OMA.P_mo_474741

open Filter

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_474741.main := by
  intro h
  obtain ⟨φ, -, -, hφ⟩ := h 1 OMA.P_mo_474741.F OMA.P_mo_474741.F_analytic
    (by ext i; simp [OMA.P_mo_474741.F]) ⟨0, by
    rw [OMA.P_mo_474741.F_deriv]
    have h2 : (fun y : OMA.P_mo_474741.V 1 => OMA.P_mo_474741.F (0, y, 0))
        = fun _ => OMA.P_mo_474741.F (0, 0, 0) := rfl
    have h3 : (fun z : OMA.P_mo_474741.V 1 => OMA.P_mo_474741.F (0, 0, z))
        = fun _ => OMA.P_mo_474741.F (0, 0, 0) := rfl
    rw [h2, h3]
    simp⟩
  have ht : Tendsto (fun t : ℝ => (fun _ => t : OMA.P_mo_474741.V 1)) (𝓝 0)
      (𝓝 (0 : OMA.P_mo_474741.V 1)) := by
    have hc : Continuous (fun t : ℝ => (fun _ => t : OMA.P_mo_474741.V 1)) := by fun_prop
    exact hc.tendsto 0
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, t = 0 := by
    filter_upwards [ht.eventually hφ] with t ht'
    have := congrFun ht' 0
    simpa [OMA.P_mo_474741.F] using this
  rw [Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, h2⟩ := h1
  have h3 := @h2 (ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  linarith
