import OMAStatements.S_mo_368605
import Mathlib

open OMA.S_mo_368605
open MeasureTheory

lemma eig_bound368 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : ℝ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' A) l) : |l| ≤ ∑ i, ∑ j, |A i j| := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hAv : Matrix.mulVec A v = l • v := by
    have := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at this
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hv.2 (funext hc)
  obtain ⟨i0, -, hi0⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |v i|) ⟨k, Finset.mem_univ _⟩
  have hpos : 0 < |v i0| := lt_of_lt_of_le (abs_pos.mpr hk) (hi0 k (Finset.mem_univ _))
  have e1 : l * v i0 = ∑ j, A i0 j * v j := by
    have := congrFun hAv i0
    simp [Matrix.mulVec, dotProduct] at this
    linarith
  have e2 : |l| * |v i0| ≤ (∑ j, |A i0 j|) * |v i0| := by
    rw [← abs_mul, e1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi0 j (Finset.mem_univ _)) (abs_nonneg _)
  have e3 : |l| ≤ ∑ j, |A i0 j| := le_of_mul_le_mul_right e2 hpos
  exact e3.trans (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i0))

theorem OMA.solution : type_of% @OMA.S_mo_368605.main := by
  intro Ω m μ _ n A lam hmeas hint hlam heig c hc
  have hAij : ∀ i j, MemLp (fun ω => A ω i j) 2 μ := fun i j =>
    (memLp_two_iff_integrable_sq (hmeas i j).aestronglyMeasurable).mpr (hint i j)
  have hgL : MemLp (fun ω => ∑ i : Fin n, ∑ j : Fin n, |A ω i j|) 2 μ := by
    apply memLp_finsetSum
    intro i _
    apply memLp_finsetSum
    intro j _
    exact (hAij i j).abs
  have hbound : ∀ ω, |lam ω| ≤ ∑ i : Fin n, ∑ j : Fin n, |A ω i j| :=
    fun ω => eig_bound368 (A ω) (lam ω) (heig ω).1
  have hlamL : MemLp lam 2 μ := hgL.of_le hlam.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hbound ω).trans (le_abs_self _))
  refine (ProbabilityTheory.meas_ge_le_variance_div_sq hlamL hc).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg c)
  refine (ProbabilityTheory.variance_le_expectation_sq hlam.aestronglyMeasurable).trans ?_
  apply MeasureTheory.integral_mono hlamL.integrable_sq hgL.integrable_sq
  intro ω
  simp only [Pi.pow_apply]
  have := hbound ω
  have h0 : 0 ≤ |lam ω| := abs_nonneg _
  nlinarith [sq_abs (lam ω)]
