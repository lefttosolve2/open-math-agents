import OMAStatements.S_mo_261287

open MeasureTheory Finset in
theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d hd c r w _ hw hr hm hbase
  have moments (n : ℕ) : m n = ∑ i, w i * r i ^ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < d
      · exact hbase ⟨n,h⟩
      · let k := n-d
        have hk : k+d=n := by dsimp [k]; omega
        rw [← hk,hm]
        calc
          _ = ∑ j : Fin d, ∑ i : Fin d, c j*(w i*r i^(k+j.val)) := by
            apply sum_congr rfl
            intro j _
            rw [ih _ (by have := j.isLt; omega),mul_sum]
          _ = ∑ i : Fin d, ∑ j : Fin d, (w i*r i^k)*(c j*r i^j.val) := by
            rw [sum_comm]
            apply sum_congr rfl
            intro i _
            apply sum_congr rfl
            intro j _
            rw [pow_add]; ring
          _ = _ := by
            apply sum_congr rfl
            intro i _
            rw [← mul_sum,← hr,pow_add]; ring
  let μ (i : Fin d) := (Real.toNNReal (w i)) • Measure.dirac (r i)
  refine ⟨∑ i, μ i, inferInstance, fun k => ?_⟩
  have hi (i : Fin d) : Integrable (fun x : ℝ => x^k) (μ i) := by
    apply Integrable.smul_measure_nnreal
    exact integrable_dirac (by simp)
  refine ⟨integrable_finsetSum_measure.mpr (fun i _ => hi i),?_⟩
  rw [integral_finsetSum_measure (fun i _ => hi i),moments]
  apply sum_congr rfl
  intro i _
  simp [μ,integral_smul_nnreal_measure,NNReal.smul_def,hw i]
