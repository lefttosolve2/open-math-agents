import OMAStatements.S_mo_368605

namespace OMA.X_mo_368605

theorem eig_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : ℝ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' A) l) :
    |l| ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hAv : A.mulVec v = l • v := by
    have := Module.End.mem_eigenspace_iff.mp hv.1
    rwa [Matrix.toLin'_apply] at this
  obtain ⟨i1, hi1⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv.2 (funext hc)
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) ⟨i1, Finset.mem_univ _⟩
  have hpos : 0 < |v i0| := lt_of_lt_of_le (abs_pos.mpr hi1) (hmax i1 (Finset.mem_univ _))
  have e : l * v i0 = ∑ j, A i0 j * v j := by
    have := congrArg (fun w => w i0) hAv
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have h1 : |l| * |v i0| ≤ (∑ j, |A i0 j|) * |v i0| := by
    rw [← abs_mul, e, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ _)) (abs_nonneg _)
  have h2 : |l| ≤ ∑ j, |A i0 j| := le_of_mul_le_mul_right h1 hpos
  refine h2.trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i0)

end OMA.X_mo_368605

open OMA.X_mo_368605 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_368605.main := by
  intro Ω m μ _ n A lam hAm hAi hlam heig c hc
  set S : Ω → ℝ := fun ω => ∑ i : Fin n, ∑ j : Fin n, |A ω i j| with hSdef
  have hb : ∀ ω, |lam ω| ≤ S ω := fun ω => eig_bound (A ω) (lam ω) (heig ω).1
  have hent : ∀ i j, MemLp (fun ω => A ω i j) 2 μ := fun i j =>
    (memLp_two_iff_integrable_sq (hAm i j).aestronglyMeasurable).mpr (hAi i j)
  have hS : MemLp S 2 μ := by
    refine memLp_finset_sum Finset.univ (f := fun i ω => ∑ j : Fin n, |A ω i j|) fun i _ => ?_
    exact memLp_finset_sum Finset.univ (f := fun j ω => |A ω i j|) fun j _ => (hent i j).abs
  have hL : MemLp lam 2 μ := by
    refine hS.of_le hlam.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans (hb ω))]
    exact hb ω
  refine (meas_ge_le_variance_div_sq hL hc).trans (ENNReal.ofReal_le_ofReal ?_)
  apply div_le_div_of_nonneg_right _ (sq_nonneg c)
  refine (variance_le_expectation_sq hlam.aestronglyMeasurable).trans ?_
  apply integral_mono hL.integrable_sq hS.integrable_sq
  intro ω
  simp only [Pi.pow_apply]
  have := hb ω
  rw [← sq_abs (lam ω)]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2
