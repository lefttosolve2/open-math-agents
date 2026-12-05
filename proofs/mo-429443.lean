import OMAStatements.S_mo_429443
open OMA.S_mo_429443
namespace OMAAux_S_mo_429443
lemma top_eq : (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)).toTopologicalSpace =
    (inferInstance : UniformSpace ℝ).toTopologicalSpace := by
  have : Topology.IsEmbedding Real.exp :=
    Real.exp_strictMono.isEmbedding_of_ordConnected (by rw [Real.range_exp]; exact Set.ordConnected_Ioi)
  exact this.isInducing.eq_induced.symm

lemma ne_unif : UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ) ≠ (inferInstance : UniformSpace ℝ) := by
  intro h
  have t : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have t' : Filter.Tendsto (fun n : ℕ => Real.exp (-((n + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) :=
    t.comp (Filter.tendsto_add_atTop_nat 1)
  have e : Filter.Tendsto (fun n : ℕ => (Real.exp (-(n : ℝ)), Real.exp (-((n + 1 : ℕ) : ℝ))))
      Filter.atTop (uniformity ℝ) :=
    (t.prodMk_nhds t').mono_right (nhds_le_uniformity 0)
  have u : Filter.Tendsto (fun n : ℕ => ((-(n : ℝ)), (-((n + 1 : ℕ) : ℝ)))) Filter.atTop
      (@uniformity ℝ (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ))) :=
    Filter.tendsto_comap_iff.mpr e
  rw [h] at u
  have d : Filter.Tendsto (fun n : ℕ => dist (-(n : ℝ)) (-((n + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_uniformity_iff_dist_tendsto_zero.mp u
  have c : (fun n : ℕ => dist (-(n : ℝ)) (-((n + 1 : ℕ) : ℝ))) = fun _ => 1 := by
    funext n
    rw [Real.dist_eq]
    push_cast
    rw [show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring, abs_one]
  rw [c] at d
  exact one_ne_zero (tendsto_nhds_unique d tendsto_const_nhds).symm
theorem main_aux :
    let ordinary : UniformSpace ℝ := inferInstance
    let exponential := UniformSpace.comap Real.exp ordinary
    exponential.toTopologicalSpace = ordinary.toTopologicalSpace ∧
      exponential ≠ ordinary  := by
  exact ⟨top_eq, ne_unif⟩
end OMAAux_S_mo_429443

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by exact @OMAAux_S_mo_429443.main_aux
