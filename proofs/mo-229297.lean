import OMAStatements.S_mo_229297
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn hδ ht hX hind
  set c : ℝ := (n : ℝ) ^ (1 + δ) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set S : Ω → ℝ := ∑ i, X i with hS
  have hSapp : ∀ ω, S ω = ∑ i, X i ω := fun ω => by rw [hS, Finset.sum_apply]
  have hSL : MemLp S 2 μ := by
    rw [hS]; exact memLp_finset_sum' Finset.univ (fun i _ => hX i)
  have hint : ∫ ω, (∑ i, X i ω) ∂μ = ∑ i, ∫ u, X i u ∂μ := by
    exact integral_finset_sum Finset.univ (fun i _ => (hX i).integrable one_le_two)
  have hvar : Var[S; μ] = ∑ i, Var[X i; μ] := by
    rw [hS]
    exact IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hind (Set.mem_univ i) (Set.mem_univ j) hij)
  have hset : {ω | t ≤ |(∑ i, X i ω) / c - (∑ i, ∫ u, X i u ∂μ) / c|}
      = {ω | c * t ≤ |S ω - ∫ x, S x ∂μ|} := by
    ext ω
    simp only [Set.mem_setOf_eq, hSapp, hint]
    rw [← sub_div, abs_div, abs_of_pos hcpos, le_div_iff₀ hcpos, mul_comm]
  rw [hset]
  calc μ {ω | c * t ≤ |S ω - ∫ x, S x ∂μ|} ≤ ENNReal.ofReal (Var[S; μ] / (c * t) ^ 2) :=
        meas_ge_le_variance_div_sq hSL (mul_pos hcpos ht)
    _ = ENNReal.ofReal ((∑ i, Var[X i; μ]) / (c * t) ^ 2) := by rw [hvar]
