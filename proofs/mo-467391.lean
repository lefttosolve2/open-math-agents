import OMAStatements.S_mo_467391
import Mathlib.Tactic

-- Problem: Information about smoothness of function from its Fourier transform
-- Upstream: formal-conjectures statements/mo-467391.lean:0 (declaration OMA.S_mo_467391.main)
-- Credit: @experimental-penguin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  dsimp
  constructor
  · intro ξ
    have hg : (fun x : ℝ => ((if x = 0 then 1 else 0 : ℝ) : ℂ) * Complex.exp (-(ξ * x) * Complex.I)) =ᵐ[volume] (fun _ : ℝ => (0 : ℂ)) := by
      apply MeasureTheory.ae_iff.mpr
      refine MeasureTheory.measure_mono_null (t := ({0} : Set ℝ)) ?_ ?_
      · intro x hx
        by_cases hx0 : x = 0
        · exact hx0
        · exfalso
          have hf : ((if x = 0 then 1 else 0 : ℝ) : ℂ) = 0 := by simp [hx0]
          change ¬((if x = 0 then 1 else 0 : ℝ) : ℂ) * Complex.exp (-(ξ * x) * Complex.I) = 0 at hx
          simp [hf] at hx
      · simp
    rw [MeasureTheory.integral_congr_ae hg]
    simp
  · intro hc
    let g : ℕ → ℝ := fun n : ℕ => (fun x : ℝ => if x = 0 then 1 else 0) (1 / (n + 1) : ℝ)
    have hseq : Tendsto (fun n : ℕ => (1 / (n + 1) : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hc0 : Tendsto g atTop (𝓝 ((fun x : ℝ => if x = 0 then 1 else 0) 0)) := by
      exact hc.continuousAt.tendsto.comp hseq
    have hcomp : Tendsto g atTop (𝓝 1) := by
      have hf0 : (fun x : ℝ => if x = 0 then 1 else 0) 0 = (1 : ℝ) := by simp
      rw [hf0] at hc0
      exact hc0
    have hzero : g =ᶠ[atTop] (fun _ : ℕ => (0 : ℝ)) := by
      filter_upwards with n
      have hne : (1 / (n + 1 : ℝ)) ≠ 0 := by positivity
      change (if 1 / (n + 1 : ℝ) = 0 then 1 else 0) = 0
      rw [if_neg hne]
    have hlim0 : Tendsto g atTop (𝓝 0) := by
      exact @Tendsto.congr' ℕ ℝ (fun _ : ℕ => (0 : ℝ)) g atTop (𝓝 0) hzero.symm tendsto_const_nhds
    have : (1 : ℝ) = 0 := tendsto_nhds_unique hcomp hlim0
    norm_num at this
