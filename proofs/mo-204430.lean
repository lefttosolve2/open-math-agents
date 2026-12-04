import OMAStatements.S_mo_204430

open OMA.S_mo_204430
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_204430.main := by
  intro d y S hS g hg
  let μ := multivariateGaussian y S
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ := fun i x => g (x i)
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hm (i : ℕ) : Measurable (X i) := hg.comp (measurable_pi_apply i)
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ : ℕ => g) (fun _ => hg)
  have hdist (i : ℕ) : IdentDistrib (X i) g P μ := by
    refine ⟨(hm i).aemeasurable, hg.aemeasurable, ?_⟩
    change Measure.map (g ∘ fun x => x i) P = Measure.map g μ
    rw [← Measure.map_map hg (measurable_pi_apply i)]
    rw [Measure.infinitePi_map_eval]
  constructor
  · intro hint
    have hX : Integrable (X 0) P := (hdist 0).symm.integrable_snd hint
    have h := strong_law_ae_real X hX (fun _ _ hij => hind.indepFun hij)
      (fun i => (hdist i).trans (hdist 0).symm)
    rw [(hdist 0).integral_eq] at h
    exact h
  · intro hLp n hn ε hε
    let A : (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun x => (∑ i ∈ Finset.range n, X i x) / (n : ℝ)
    have hXLp (i : ℕ) : MemLp (X i) 2 P := (hdist i).symm.memLp_snd hLp
    have hALp : MemLp A 2 P := by
      simpa only [A, div_eq_mul_inv, mul_comm] using
        (memLp_finsetSum (Finset.range n) (fun i _ => hXLp i)).const_mul (n : ℝ)⁻¹
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hmean : ∫ x, A x ∂P = ∫ z, g z ∂μ := by
      dsimp only [A]
      rw [integral_div, integral_finsetSum _ (fun i _ => (hXLp i).integrable (by norm_num))]
      simp_rw [(hdist _).integral_eq]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have hsum : Var[(fun x => ∑ i ∈ Finset.range n, X i x); P] = (n : ℝ) * Var[g; μ] := by
      have hfun : (fun x => ∑ i ∈ Finset.range n, X i x) = ∑ i : Fin n, X i := by
        funext x
        rw [Finset.sum_apply]
        exact (Fin.sum_univ_eq_sum_range (fun i => X i x) n).symm
      rw [hfun, variance_sum (fun i : Fin n => hXLp i)]
      have hc (i : Fin n) : (∑ j : Fin n, cov[X i, X j; P]) = Var[g; μ] := by
        classical
        rw [Finset.sum_eq_single i]
        · rw [covariance_self (hm i).aemeasurable, (hdist i).variance_eq]
        · intro j _ hji
          exact (hind.indepFun (fun h => hji (Fin.ext h.symm))).covariance_eq_zero
            (hXLp i) (hXLp j)
        · simp
      simp_rw [hc]
      simp [nsmul_eq_mul]
    have hvar : Var[A; P] = Var[g; μ] / (n : ℝ) := by
      have hA : A = fun x => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i x) := by
        funext x
        simp [A, div_eq_mul_inv, mul_comm]
      rw [hA, variance_const_mul, hsum]
      field_simp
    have hb := meas_ge_le_variance_div_sq hALp hε
    rw [hmean, hvar, div_div] at hb
    exact hb
