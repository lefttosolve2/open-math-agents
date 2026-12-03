import OMAStatements.S_mo_229297
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn hδ ht hX hind
  set N : ℝ := (n : ℝ) ^ (1 + δ) with hN
  have hNpos : 0 < N := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set S : Ω → ℝ := ∑ i, X i with hS
  have hSapp : ∀ ω, S ω = ∑ i, X i ω := fun ω => by simp [hS, Finset.sum_apply]
  have hSmem : MemLp S 2 μ := memLp_finsetSum' _ (fun i _ => hX i)
  set Y : Ω → ℝ := fun ω => N⁻¹ * S ω with hY
  have hYmem : MemLp Y 2 μ := hSmem.const_mul N⁻¹
  have hint : ∫ u, S u ∂μ = ∑ i, ∫ u, X i u ∂μ := by
    simp_rw [hSapp]
    exact integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))
  have hEY : μ[Y] = (∑ i, ∫ u, X i u ∂μ) / N := by
    rw [hY, integral_const_mul, hint, div_eq_inv_mul]
  have hVS : variance S μ = ∑ i, variance (X i) μ := by
    rw [hS]
    exact IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hind (Set.mem_univ i) (Set.mem_univ j) hij)
  have hVY : variance Y μ = (∑ i, variance (X i) μ) / N ^ 2 := by
    rw [hY, variance_const_mul, hVS]
    field_simp
  have key := meas_ge_le_variance_div_sq hYmem ht
  have hset : {ω | t ≤ |(∑ i, X i ω) / N - (∑ i, ∫ u, X i u ∂μ) / N|} = {ω | t ≤ |Y ω - μ[Y]|} := by
    ext ω
    have : Y ω = (∑ i, X i ω) / N := by rw [hY]; dsimp only; rw [hSapp, div_eq_inv_mul]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hEY, this]
  rw [hset]
  refine key.trans (le_of_eq ?_)
  congr 1
  rw [hVY]
  field_simp
