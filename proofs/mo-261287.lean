import OMAStatements.S_mo_261287

open OMA.S_mo_261287

namespace OMA.P_mo_261287
end OMA.P_mo_261287

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d hd c roots weights hinj hw hroots hrec hinit
  have hm : ∀ k, m k = ∑ i, weights i * roots i ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases lt_or_ge k d with hk | hk
      · exact hinit ⟨k, hk⟩
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [hrec]
        have h1 : ∀ j : Fin d, m (k' + j) = ∑ i, weights i * roots i ^ (k' + (j:ℕ)) :=
          fun j => ih _ (by omega)
        simp_rw [h1, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add, hroots i, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]; ring
  have hint : ∀ (k : ℕ) (i : Fin d), Integrable (fun x : ℝ => x ^ k)
      (ENNReal.ofReal (weights i) • Measure.dirac (roots i)) := fun k i =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  haveI : ∀ i, IsFiniteMeasure (ENNReal.ofReal (weights i) • Measure.dirac (roots i)) :=
    fun i => Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ⟨∑ i, ENNReal.ofReal (weights i) • Measure.dirac (roots i), inferInstance, fun k => ?_⟩
  refine ⟨integrable_finsetSum_measure.2 (fun i _ => hint k i), ?_⟩
  rw [integral_finsetSum_measure (fun i _ => hint k i), hm k]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
