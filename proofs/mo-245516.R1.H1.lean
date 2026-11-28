import OMAReductions.R_mo_245516_R1

-- Step mo-245516.R1.H1: hypothesis H1 of reduction mo-245516.R1
-- Credit: @Williamnowak

/-!
Finite Auerbach systems.

In a finite-dimensional real normed space with a basis indexed by `Fin n`, maximise the absolute
value of the determinant over `n`-tuples of unit vectors. At a maximiser `y`, the functional
`v ↦ det (y with v in place i) / det y` has norm at most one and takes the value `δ i j` at `y j`
(Auerbach's lemma). In an infinite-dimensional space we apply this in the span of `n` linearly
independent vectors and extend the functionals by Hahn–Banach.
-/

namespace OMA.Auerbach

open Module

theorem auerbach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (b : Basis (Fin n) ℝ E) :
    ∃ y : Fin n → E, (∀ j, ‖y j‖ = 1) ∧
      ∀ i, ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ ∀ j, f (y j) = if i = j then 1 else 0 := by
  classical
  have hcont : Continuous fun v : Fin n → E => b.det v := by
    simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    change Continuous fun v : Fin n → E => b.coord i (v j)
    exact ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
  let K : Set (Fin n → E) := Set.pi Set.univ fun _ => Metric.sphere (0 : E) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_sphere 0 1
  have hb0 : ∀ j, ‖b j‖ ≠ 0 := fun j => norm_ne_zero_iff.2 (b.ne_zero j)
  let y₀ : Fin n → E := fun j => ‖b j‖⁻¹ • b j
  have hy₀ : y₀ ∈ K := fun j _ => by
    simp only [y₀, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hb0 j)
  have hd₀ : b.det y₀ ≠ 0 := by
    have h : b.det y₀ = (∏ j, ‖b j‖⁻¹) • b.det b := (b.det).map_smul_univ _ _
    rw [h, Basis.det_self, smul_eq_mul, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hb0 j)
  obtain ⟨y, hyK, hmax⟩ := hK.exists_isMaxOn ⟨y₀, hy₀⟩
    (continuous_abs.comp hcont).continuousOn
  have hle : ∀ z ∈ K, |b.det z| ≤ |b.det y| := isMaxOn_iff.1 hmax
  have hyn : ∀ j, ‖y j‖ = 1 := fun j => mem_sphere_zero_iff_norm.1 (hyK j (Set.mem_univ j))
  have hd : b.det y ≠ 0 := by
    intro h
    have h1 := hle y₀ hy₀
    rw [h, abs_zero] at h1
    exact hd₀ (abs_nonpos_iff.1 h1)
  refine ⟨y, hyn, fun i => ?_⟩
  let L : E →ₗ[ℝ] ℝ := (b.det y)⁻¹ • (b.det).toMultilinearMap.toLinearMap y i
  have hL : ∀ v, L v = (b.det y)⁻¹ * b.det (Function.update y i v) := fun v => rfl
  refine ⟨LinearMap.toContinuousLinearMap L, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    change ‖L v‖ ≤ 1 * ‖v‖
    rw [hL, one_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rcases eq_or_ne v 0 with rfl | hv
    · rw [(b.det).map_update_zero]
      simp
    · have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have hu : Function.update y i (‖v‖⁻¹ • v) ∈ K := by
        intro j _
        by_cases hj : j = i
        · subst hj
          simp [norm_smul, inv_mul_cancel₀ hv0]
        · simpa [Function.update_of_ne hj] using hyK j (Set.mem_univ j)
      have h1 := hle _ hu
      have h2 : b.det (Function.update y i v) =
          ‖v‖ * b.det (Function.update y i (‖v‖⁻¹ • v)) := by
        rw [(b.det).map_update_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
      have hpos : 0 < |b.det y| := abs_pos.2 hd
      rw [h2, abs_mul, abs_norm]
      calc |b.det y|⁻¹ * (‖v‖ * |b.det (Function.update y i (‖v‖⁻¹ • v))|)
          ≤ |b.det y|⁻¹ * (‖v‖ * |b.det y|) := by gcongr
        _ = ‖v‖ := by field_simp
  · intro j
    change L (y j) = _
    rw [hL]
    split_ifs with hij
    · subst hij
      rw [Function.update_eq_self, inv_mul_cancel₀ hd]
    · have h0 : b.det (Function.update y i (y j)) = 0 :=
        (b.det).map_eq_zero_of_eq _ (i := i) (j := j)
          (by simp [Function.update_of_ne (Ne.symm hij)]) hij
      rw [h0, mul_zero]

end OMA.Auerbach

theorem OMA.solution : OMA.R_mo_245516_R1.H1 := by
  classical
  intro X _ _ _ _ hX s
  have hrank : ((s.card : ℕ) : Cardinal) ≤ Module.rank ℝ X := by
    by_contra h
    exact hX (Module.rank_lt_aleph0_iff.1 ((not_le.1 h).trans (Cardinal.natCast_lt_aleph0)))
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hrank
  let b : Module.Basis (Fin s.card) ℝ (Submodule.span ℝ (Set.range v)) := Module.Basis.span hv
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) := Module.Finite.of_basis b
  obtain ⟨y', hy', hf'⟩ := OMA.Auerbach.auerbach b
  refine ⟨fun k => if h : k ∈ s then (y' (s.equivFin ⟨k, h⟩) : X) else 0,
    fun j hj => ?_, fun i hi => ?_⟩
  · beta_reduce
    rw [dif_pos hj]
    exact hy' _
  · obtain ⟨f, hf1, hf2⟩ := hf' (s.equivFin ⟨i, hi⟩)
    obtain ⟨g, hg1, hg2⟩ := exists_extension_norm_eq (Submodule.span ℝ (Set.range v)) f
    refine ⟨g, hg2.le.trans hf1, fun j hj => ?_⟩
    beta_reduce
    rw [dif_pos hj, hg1, hf2]
    simp only [s.equivFin.apply_eq_iff_eq, Subtype.mk.injEq]
