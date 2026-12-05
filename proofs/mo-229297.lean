import OMAStatements.S_mo_229297

/-!
# Proof for MathOverflow 229297

A nonasymptotic two-sided Chebyshev tail bound for the power-normalized sum of pairwise
independent `L²` random variables `(∑ i, X i) / n ^ (1 + δ)`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn _ ht hX hindep
  let c : ℝ := (n : ℝ) ^ (1 + δ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (1 + δ)
  let Y : Ω → ℝ := fun ω => (∑ i : Fin n, X i ω) / c
  have hS_mem : MemLp (fun ω => ∑ i : Fin n, X i ω) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ => hX i
  have hY_mem : MemLp Y 2 μ := by
    have hmul : (fun ω => c⁻¹ * ∑ i : Fin n, X i ω) = Y := by
      ext ω
      simp [Y, div_eq_inv_mul]
    rw [← hmul]
    exact hS_mem.const_mul c⁻¹
  have hY_int : μ[Y] = (∑ i : Fin n, ∫ u, X i u ∂μ) / c := by
    change ∫ ω, (∑ i : Fin n, X i ω) / c ∂μ = _
    rw [integral_div, integral_finsetSum _ fun i _ => (hX i).integrable one_le_two]
  have hvarS : variance (∑ i : Fin n, X i) μ = ∑ i : Fin n, variance (X i) μ :=
    IndepFun.variance_sum (fun i _ => hX i) ((Finset.coe_univ (α := Fin n)).symm ▸ hindep)
  have hvarY : variance Y μ = (∑ i : Fin n, variance (X i) μ) / c ^ 2 := by
    have hmul : (fun ω => c⁻¹ * ∑ i : Fin n, X i ω) = Y := by
      ext ω
      simp [Y, div_eq_inv_mul]
    rw [← hmul, variance_const_mul c⁻¹ (fun ω => ∑ i : Fin n, X i ω)]
    have hS_eq : (fun ω => ∑ i : Fin n, X i ω) = ∑ i : Fin n, X i := by
      ext ω
      simp
    rw [hS_eq, hvarS]
    ring
  have hcheb := meas_ge_le_variance_div_sq hY_mem ht
  have hset : {ω | t ≤ |(∑ i : Fin n, X i ω) / c - (∑ i : Fin n, ∫ u, X i u ∂μ) / c|} =
      {ω | t ≤ |Y ω - μ[Y]|} := by
    ext ω
    simp [Y, hY_int]
  rw [show (n : ℝ) ^ (1 + δ) = c from rfl, hset]
  refine hcheb.trans ?_
  rw [hvarY, div_div, ← mul_pow]
