import OMAStatements.S_mo_188358

open OMA.S_mo_188358 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_188358.main := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} with hK
  set R := K.reflection with hR
  set e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with he1
  have hRe1 : R e1 = -e1 := by
    apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    rw [hK, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [he1, EuclideanSpace.inner_single_left]
  have hRinv : ∀ p, R (R p) = p := fun p => Submodule.reflection_reflection K p
  have hRc : ∀ t : ℝ, R (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    intro t
    apply Submodule.reflection_mem_subspace_eq_self
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => b p * b (R p)
  have hRcont : ContDiff ℝ (⊤ : ℕ∞) (fun p => R p) := R.toContinuousLinearEquiv.contDiff
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := b.contDiff.mul (b.contDiff.comp hRcont)
  have hgR : ∀ p, g (R p) = g p := by
    intro p
    simp only [g, hRinv]
    exact mul_comm _ _
  have hgsupp : HasCompactSupport g := b.hasCompactSupport.mul_right
  have hg1 : g e1 = 1 := by
    have h1 : b e1 = 1 := b.one_of_mem_closedBall (by simp [he1, b])
    have h2 : b (R e1) = 1 := b.one_of_mem_closedBall (by simp [he1, b])
    simp [g, h1, h2]
  refine ⟨fun p => inner ℝ p e1 * g p, ?_, ?_, ⟨e1, ?_⟩, ?_⟩
  · exact (contDiff_id.inner ℝ contDiff_const).mul hg
  · exact hgsupp.mul_left
  · show inner ℝ e1 e1 * g e1 ≠ 0
    rw [hg1]
    simp [he1]
  · intro t _ z
    set S : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun p : EuclideanSpace ℝ (Fin 2) =>
        ‖p - t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖) ⁻¹' {z} with hS
    have hSR : R ⁻¹' S = S := by
      ext p
      simp only [hS, Set.mem_preimage, Set.mem_singleton_iff]
      have : ‖R p - t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ =
          ‖p - t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := by
        rw [← hRc t, ← map_sub, LinearIsometryEquiv.norm_map]
        rw [hRc t]
      rw [this]
    have hodd : ∀ p, inner ℝ (R p) e1 * g (R p) = -(inner ℝ p e1 * g p) := by
      intro p
      have : inner ℝ (R p) e1 = - inner ℝ p e1 := by
        have h := LinearIsometryEquiv.inner_map_map R p e1
        rw [hRe1, inner_neg_right] at h
        linarith
      rw [this, hgR]
      ring
    have hmp : MeasurePreserving R μH[1] μH[1] :=
      IsometryEquiv.measurePreserving_hausdorffMeasure R.toIsometryEquiv 1
    have hme : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
    have key := hmp.setIntegral_preimage_emb hme (fun p => inner ℝ p e1 * g p) S
    rw [hSR] at key
    simp only [hodd, integral_neg] at key
    linarith
