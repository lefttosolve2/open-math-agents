import OMAStatements.S_mo_261287

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d _hd c roots weights _hinj hw hchar hrec hinit
  have hm_eq : ∀ k : ℕ, m k = ∑ i : Fin d, weights i * roots i ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hlt : k < d
      · exact hinit ⟨k, hlt⟩
      · obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = q + d := ⟨k - d, by omega⟩
        rw [hrec q]
        have hsub : ∀ j : Fin d, m (q + (j : ℕ)) =
            ∑ i : Fin d, weights i * roots i ^ (q + (j : ℕ)) :=
          fun j => ih (q + (j : ℕ)) (by omega)
        calc
          ∑ j : Fin d, c j * m (q + (j : ℕ))
              = ∑ j : Fin d, c j * ∑ i : Fin d, weights i * roots i ^ (q + (j : ℕ)) := by
                refine Finset.sum_congr rfl fun j _ => by rw [hsub j]
          _ = ∑ j : Fin d, ∑ i : Fin d, c j * (weights i * roots i ^ (q + (j : ℕ))) := by
                refine Finset.sum_congr rfl fun j _ => Finset.mul_sum ..
          _ = ∑ i : Fin d, ∑ j : Fin d, c j * (weights i * roots i ^ (q + (j : ℕ))) :=
                Finset.sum_comm
          _ = ∑ i : Fin d, weights i * roots i ^ q * ∑ j : Fin d, c j * roots i ^ (j : ℕ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [pow_add]
                ring
          _ = ∑ i : Fin d, weights i * roots i ^ (q + d) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← hchar i, pow_add]
                ring
  let μ : Measure ℝ := ∑ i : Fin d, ENNReal.ofReal (weights i) • Measure.dirac (roots i)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one]
    exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.ofReal_lt_top
  refine ⟨μ, hfin, fun k => ?_⟩
  have hint : Integrable (fun x : ℝ => x ^ k) μ := by
    refine integrable_finset_sum_measure.mpr fun i _ => ?_
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact integrable_dirac (by simp)
  refine ⟨hint, ?_⟩
  rw [hm_eq k]
  simp only [μ]
  rw [integral_finset_sum_measure (fun i _ =>
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i),
    integral_dirac' _ _ (Continuous.stronglyMeasurable (continuous_pow k)), smul_eq_mul]
