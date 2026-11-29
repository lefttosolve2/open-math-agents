import OMAStatements.S_mo_200503
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_200503.main := by
  intro Ω _ μ _ X l u hindep hident hbound p a t ε hε
  dsimp only
  set m : ℝ := ∫ ω, X 0 ω ∂μ
  set Y : Ω → ℝ := fun ω => ∑ i : Fin p, a i * X (t - (i.val : ℤ) - 1) ω
  let idx : Fin p → ℤ := fun i => t - (i.val : ℤ) - 1
  have hidx : Function.Injective idx := by
    intro i j h
    ext
    dsimp [idx] at h
    omega
  let W : Fin p → Ω → ℝ := fun i ω => a i * (X (idx i) ω - m)
  let Z : Ω → ℝ := fun ω => ∑ i : Fin p, W i ω
  have hYZ : ∀ ω, Y ω - m = Z ω + ((∑ i : Fin p, a i) - 1) * m := by
    intro ω
    simp only [Y, Z, W, idx, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hsub : {ω | ε + |((∑ i : Fin p, a i) - 1) * m| ≤ |Y ω - m|} ⊆
      {ω | ε ≤ Z ω} ∪ {ω | ε ≤ -Z ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have h1 : |Y ω - m| ≤ |Z ω| + |((∑ i : Fin p, a i) - 1) * m| := by
      rw [hYZ ω]
      exact abs_add_le _ _
    have h2 : ε ≤ |Z ω| := by linarith
    exact le_abs.mp h2
  have hsplit : μ.real {ω | ε + |((∑ i : Fin p, a i) - 1) * m| ≤ |Y ω - m|} ≤
      μ.real {ω | ε ≤ Z ω} + μ.real {ω | ε ≤ -Z ω} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  let ci : Fin p → ℝ≥0 := fun i => NNReal.mk ((a i) ^ 2) (sq_nonneg (a i)) * ((‖u - l‖₊ / 2) ^ 2)
  let c : ℝ≥0 := ∑ i : Fin p, ci i
  have hW_indep : iIndepFun W μ :=
    (hindep.precomp hidx).comp (fun i x => a i * (x - m)) (fun i => by fun_prop)
  have hW_subG : ∀ i : Fin p, HasSubgaussianMGF (W i) (ci i) μ := by
    intro i
    have h0 : HasSubgaussianMGF (fun ω => X (idx i) ω - ∫ ω, X (idx i) ω ∂μ)
        ((‖u - l‖₊ / 2) ^ 2) μ :=
      hasSubgaussianMGF_of_mem_Icc (hident (idx i)).aemeasurable_fst (hbound (idx i))
    have h1 : HasSubgaussianMGF (fun ω => X (idx i) ω - m) ((‖u - l‖₊ / 2) ^ 2) μ := by
      simpa only [(hident (idx i)).integral_eq, m] using h0
    exact h1.const_mul (a i)
  have hZ : HasSubgaussianMGF Z c μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hW_indep (s := Finset.univ) (fun i _ => hW_subG i)
  have hpos : μ.real {ω | ε ≤ Z ω} ≤ Real.exp (-ε ^ 2 / (2 * (c : ℝ))) :=
    hZ.measure_ge_le hε
  have hneg : μ.real {ω | ε ≤ -Z ω} ≤ Real.exp (-ε ^ 2 / (2 * (c : ℝ))) :=
    hZ.neg.measure_ge_le hε
  have hc : (2 : ℝ) * (c : ℝ) = ((u - l) ^ 2 * ∑ i : Fin p, (a i) ^ 2) / 2 := by
    simp only [c, ci, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_pow,
      NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_ofNat, ← Finset.sum_mul,
      div_pow, sq_abs]
    ring
  have hexp : -ε ^ 2 / (2 * (c : ℝ)) = -2 * ε ^ 2 / ((u - l) ^ 2 * ∑ i : Fin p, (a i) ^ 2) := by
    rw [hc, div_div_eq_mul_div]
    ring
  rw [hexp] at hpos hneg
  linarith
