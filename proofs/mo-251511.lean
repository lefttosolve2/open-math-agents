import OMAStatements.S_mo_251511

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_251511.main := by
  intro x
  set μ := gaussianReal 0 1 with hμ
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  set a := Real.exp (x / 2) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hax : a ^ 2 = Real.exp x := by rw [ha, ← Real.exp_nat_mul]; congr 1; ring
  have hset : {z : ℝ | Real.log (z ^ 2) ≤ x} \ {0} = Icc (-a) a \ {0} := by
    ext z
    simp only [mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_Icc]
    constructor
    · rintro ⟨h, hz⟩
      refine ⟨?_, hz⟩
      have hz2 : 0 < z ^ 2 := by positivity
      have : z ^ 2 ≤ Real.exp x := (Real.log_le_iff_le_exp hz2).1 h
      exact abs_le_of_sq_le_sq' (by rw [hax]; exact this) ha0.le
    · rintro ⟨h, hz⟩
      refine ⟨?_, hz⟩
      have hz2 : 0 < z ^ 2 := by positivity
      rw [Real.log_le_iff_le_exp hz2, ← hax]
      nlinarith [h.1, h.2]
  have h0 : μ {0} = 0 := measure_singleton 0
  have h1 : μ.real {z : ℝ | Real.log (z ^ 2) ≤ x} = μ.real (Icc (-a) a) := by
    have e1 : μ.real ({z : ℝ | Real.log (z ^ 2) ≤ x} \ {0}) = μ.real {z : ℝ | Real.log (z ^ 2) ≤ x} :=
      measureReal_congr (diff_null_ae_eq_self h0)
    have e2 : μ.real (Icc (-a) a \ {0}) = μ.real (Icc (-a) a) :=
      measureReal_congr (diff_null_ae_eq_self h0)
    rw [← e1, ← e2, hset]
  have hunion : Iio (-a) ∪ Icc (-a) a = Iic a := by
    ext z; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]; constructor
    · rintro (h | h) <;> [linarith; exact h.2]
    · intro h; by_cases h' : z < -a
      · exact Or.inl h'
      · exact Or.inr ⟨le_of_not_gt h', h⟩
  have h2 : μ.real (Iic a) = μ.real (Iio (-a)) + μ.real (Icc (-a) a) := by
    rw [← hunion, measureReal_union _ measurableSet_Icc]
    rw [Set.disjoint_left]; intro z h1 h2; exact absurd h2.1 (not_le.2 h1)
  have h3 : μ.real (Iio (-a)) = μ.real (Ioi a) := by
    have hm : μ.map (fun x ↦ -x) = μ := by rw [hμ, gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← hm]
    rw [map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1; ext z; simp
  have h4 : μ.real (Ioi a) = 1 - μ.real (Iic a) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [h1, cdf_eq_real]
  linarith
