import OMAStatements.S_mo_123556

-- Problem: Expected distance of a random point to the convex hull of N other points
-- Upstream: formal-conjectures statements/mo-123556.lean:0 (declaration OMA.S_mo_123556.main)
-- Credit: @sambabob (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- The scout plan suggested pairing opposite shifts by simultaneous sign reversal.
-- Hugh Thomas's answer at https://mathoverflow.net/questions/123556 treats the
-- rotationally symmetric case by pairing opposite directions.

open MeasureTheory ProbabilityTheory
open OMA.S_mo_123556

namespace OMA.Mo123556
private theorem hull_convex {d N : ℕ} (X : Sample d N) : Convex ℝ (hull X) :=
  (convex_stdSimplex ℝ (Fin N)).linear_image (barycenter X)

private theorem hull_compact {d N : ℕ} (X : Sample d N) : IsCompact (hull X) :=
  (isCompact_stdSimplex ℝ (Fin N)).image (barycenter X).continuous_of_finiteDimensional

private theorem convex_hullDist {d N : ℕ} (hN : 0 < N) (X : Sample d N) :
    ConvexOn ℝ Set.univ (hullDist X) := by
  have hne : (hull X).Nonempty :=
    Set.Nonempty.image _ ⟨_, single_mem_stdSimplex ℝ (⟨0, hN⟩ : Fin N)⟩
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨p, hp, hxp⟩ := (hull_compact X).exists_infDist_eq_dist hne (X 0 + x)
  obtain ⟨q, hq, hyq⟩ := (hull_compact X).exists_infDist_eq_dist hne (X 0 + y)
  have hpq := hull_convex X hp hq ha hb hab
  simp only [hullDist, hxp, hyq, dist_eq_norm, smul_eq_mul]
  calc
    Metric.infDist (X 0 + (a • x + b • y)) (hull X) ≤
      ‖X 0 + (a • x + b • y) - (a • p + b • q)‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hpq
    _ = ‖a • (X 0 + x - p) + b • (X 0 + y - q)‖ := by
      congr 1
      rw [smul_sub, smul_sub, smul_add, smul_add]
      calc
        _ = (a • X 0 + b • X 0) + (a • x + b • y) - (a • p + b • q) := by
          rw [← add_smul, hab, one_smul]
        _ = _ := by abel
    _ ≤ a * ‖X 0 + x - p‖ + b * ‖X 0 + y - q‖ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        using norm_add_le (a • (X 0 + x - p)) (b • (X 0 + y - q))


private theorem barycenter_apply {d N : ℕ} (X : Sample d N) (w : Fin N → ℝ) :
    barycenter X w = ∑ i : Fin N, w i • X i.succ := by
  simp [barycenter, LinearMap.sum_apply]

private theorem continuous_hullDist {d N : ℕ} (s : Vec d) :
    Continuous (fun X : Sample d N => hullDist X s) := by
  have hf : Continuous (fun p : Sample d N × (Fin N → ℝ) =>
        dist (p.1 0 + s) (barycenter p.1 p.2)) := by
    simp only [barycenter_apply]
    fun_prop
  have h := (isCompact_stdSimplex ℝ (Fin N)).continuous_sInf
    (f := fun (X : Sample d N) w => dist (X 0 + s) (barycenter X w)) hf
  convert h using 1
  funext X
  rw [hullDist, Metric.infDist_eq_iInf, iInf]
  change sInf (Set.range ((hull X).domRestrict (dist (X 0 + s)))) = _
  rw [Set.range_domRestrict, hull, Set.image_image]

private theorem vertex_mem_hull {d N : ℕ} (X : Sample d N) (i : Fin N) :
    X i.succ ∈ hull X := by
  classical
  refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
  rw [barycenter_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem integrable_hullDist {d N : ℕ} (hN : 0 < N)
    (cov : Matrix (Fin d) (Fin d) ℝ) (s : Vec d) :
    Integrable (fun X : Sample d N => hullDist X s) (joint N cov) := by
  let i : Fin N := ⟨0, hN⟩
  have heval (j : Fin (N + 1)) :
      Integrable (fun X : Sample d N => X j) (joint N cov) :=
    (measurePreserving_eval (fun _ : Fin (N + 1) => multivariateGaussian 0 cov) j)
      |>.integrable_comp_of_integrable IsGaussian.integrable_id
  let _ : IsProbabilityMeasure (joint N cov) := by
    unfold joint
    infer_instance
  refine (((heval 0).add (integrable_const s)).sub (heval i.succ)).norm.mono'
    (continuous_hullDist s).aestronglyMeasurable (Filter.Eventually.of_forall fun X => ?_)
  change ‖Metric.infDist (X 0 + s) (hull X)‖ ≤ ‖X 0 + s - X i.succ‖
  rw [Real.norm_of_nonneg Metric.infDist_nonneg, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (vertex_mem_hull X i)

private theorem gaussian_neg {d : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    MeasurePreserving (fun x : Vec d => -x) (multivariateGaussian 0 cov)
      (multivariateGaussian 0 cov) := by
  have hm : Measurable (fun x : Vec d => -x) := by fun_prop
  refine ⟨hm, IsGaussian.ext ?_ ?_⟩
  · rw [integral_map hm.aemeasurable continuous_id.aestronglyMeasurable]
    change (∫ x : Vec d, -x ∂(multivariateGaussian 0 cov)) =
      ∫ x : Vec d, x ∂(multivariateGaussian 0 cov)
    rw [integral_neg, integral_id_multivariateGaussian, neg_zero]
  · ext u v
    change covarianceBilin ((multivariateGaussian 0 cov).map (-ContinuousLinearMap.id ℝ (Vec d)))
      u v = _
    rw [covarianceBilin_map (IsGaussian.memLp_two_id)]
    simp [ContinuousLinearMap.adjoint_id]

private theorem joint_neg {d N : ℕ} (cov : Matrix (Fin d) (Fin d) ℝ) :
    MeasurePreserving (fun X : Sample d N => -X) (joint N cov) (joint N cov) :=
  measurePreserving_pi _ _ (fun _ => gaussian_neg cov)

private theorem hull_neg {d N : ℕ} (X : Sample d N) :
    hull (-X) = (fun p : Vec d => -p) '' hull X := by
  unfold hull
  rw [Set.image_image]
  congr 1
  funext w
  simp [barycenter_apply, Finset.sum_neg_distrib]

private theorem hullDist_neg {d N : ℕ} (X : Sample d N) (s : Vec d) :
    hullDist (-X) s = hullDist X (-s) := by
  rw [hullDist, hull_neg, hullDist]
  have hneg : Isometry (fun p : Vec d => -p) := isometry_neg
  simpa only [Pi.neg_apply, neg_add, neg_neg] using
    Metric.infDist_image (x := X 0 + -s) (t := hull X) hneg

end OMA.Mo123556

open OMA.Mo123556 in
theorem OMA.solution : type_of% @OMA.S_mo_123556.main := by
  intro d N _ hN cov _ s
  have hint := integrable_hullDist hN cov
  refine ⟨hint 0, hint s, ?_⟩
  have hsym : (∫ X, hullDist X (-s) ∂(joint N cov)) = ∫ X, hullDist X s ∂(joint N cov) := by
    have h := integral_map (μ := joint N cov) (joint_neg (N := N) cov).measurable.aemeasurable
      (continuous_hullDist s).aestronglyMeasurable
    rw [(joint_neg cov).map_eq] at h
    simpa only [hullDist_neg] using h.symm
  have hmid (X : Sample d N) : hullDist X 0 ≤ (1 / 2 : ℝ) * (hullDist X s + hullDist X (-s)) := by
    have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
    have h := (convex_hullDist hN X).2 (Set.mem_univ s) (Set.mem_univ (-s))
      hhalf hhalf (by norm_num)
    simpa only [smul_neg, add_neg_cancel, smul_eq_mul, mul_add] using h
  have hle := integral_mono (hint 0) (((hint s).add (hint (-s))).const_mul (1 / 2))
    hmid
  rw [integral_const_mul] at hle
  simp only [Pi.add_apply, integral_add (hint s) (hint (-s)), hsym] at hle
  linarith
