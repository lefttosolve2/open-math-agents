import OMAStatements.S_mo_187032

namespace OMA.X_mo_187032

open OMA.S_mo_187032 MeasureTheory Set

noncomputable def xi (μ : SignedMeasure unitInterval) : ℝ := cumulative μ 0

noncomputable def pt (k : ℕ) : unitInterval :=
  ⟨1 / ((k : ℝ) + 1), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]⟩

noncomputable def dm (a : unitInterval) : SignedMeasure unitInterval := VectorMeasure.dirac a (1 : ℝ)

lemma xi_pt (k : ℕ) : xi (dm (pt k)) = 0 := by
  unfold xi cumulative dm
  apply VectorMeasure.dirac_apply_of_notMem
  intro h
  have h' : ((pt k : unitInterval) : ℝ) ≤ 0 := h
  have : (0 : ℝ) < ((pt k : unitInterval) : ℝ) := by
    show (0 : ℝ) < 1 / ((k : ℝ) + 1)
    positivity
  linarith

lemma xi_zero : xi (dm 0) = 1 := by
  unfold xi cumulative dm
  exact VectorMeasure.dirac_apply_of_mem measurableSet_Iic (Set.mem_Iic.2 le_rfl)

lemma pairing (a : unitInterval) (f : C(unitInterval, ℝ)) :
    (∫ᵛ t, f t ∂<•(dm a)) = f a := by
  unfold dm
  rw [VectorMeasure.integral_dirac]
  simp

lemma pt_tendsto : Filter.Tendsto pt Filter.atTop (nhds 0) := by
  rw [tendsto_subtype_rng]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end OMA.X_mo_187032

open OMA.S_mo_187032 OMA.X_mo_187032 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := by
  intro h
  have hc := h {u | IsTimeChange u} (fun u hu => hu) xi (by
    intro ε hε
    refine ⟨1, one_pos, ?_⟩
    intro u hu _ μ ν hμν
    have h0 : xi ν = xi μ := by
      unfold xi
      rw [hμν 0, hu.2.1]
    rw [h0, sub_self, abs_zero]
    exact hε.le)
  letI : TopologicalSpace (SignedMeasure unitInterval) := weakStar
  have hT : @Filter.Tendsto _ _ (fun k => dm (pt k)) Filter.atTop (@nhds _ weakStar (dm 0)) := by
    rw [@nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
    intro f
    simp only [Function.comp_def, pairing]
    exact (f.continuous.tendsto 0).comp pt_tendsto
  have t1 := (hc.tendsto (dm 0)).comp hT
  have t2 : Filter.Tendsto (xi ∘ fun k => dm (pt k)) Filter.atTop (nhds 0) := by
    simp only [Function.comp_def, xi_pt]
    exact tendsto_const_nhds
  have := tendsto_nhds_unique t1 t2
  rw [xi_zero] at this
  norm_num at this
