import OMAReductions.R_Erdos5_erdos_5_R2
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos5_erdos_5_R2.H1 := by
  intro h2 C hC
  have hfreq : ∀ M : ℕ, ∃ᶠ n in atTop, |Erdos5.normalizedGap n - C| < 1 / ((M : ℝ) + 1) :=
    fun M => Filter.frequently_atTop.mpr (fun N => h2 C hC M N)
  obtain ⟨φ, hφ, hP⟩ := Filter.extraction_forall_of_frequently hfreq
  refine ⟨φ, hφ, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨m, fun i hi => ?_⟩
  rw [Real.dist_eq]
  have h1 := hP i
  have hmi : (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h3 : 1 / ((i : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith
