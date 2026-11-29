import OMAStatements.S_mo_207157

open scoped BigOperators
open Set OMA.S_mo_207157

private lemma simplex_image {m n : ℕ} (v : Fin m → V n) :
    (fun w : Fin m → ℝ => ∑ i, w i • v i) '' stdSimplex ℝ (Fin m) =
    convexHull ℝ (range v) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] V n :=
    ∑ i, (LinearMap.proj (R := ℝ) i).smulRight (v i)
  have hl (w : Fin m → ℝ) : L w = ∑ i, w i • v i := by
    simp [L, LinearMap.sum_apply]
  change _ = _
  simp_rw [← hl]
  rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← range_comp]
  congr 1
  apply congr_arg range
  funext i
  simp [Function.comp_def, hl, Pi.single_apply, ite_smul]

theorem OMA.solution : type_of% @OMA.S_mo_207157.main := by
  constructor
  · intro m n v
    cases m with
    | zero => simp [vertexFunction, convexHull_empty]
    | succ m =>
      have hn : (stdSimplex ℝ (Fin (m + 1))).Nonempty :=
        ⟨Pi.single 0 1, single_mem_stdSimplex ℝ _⟩
      ext x
      change vertexFunction v x ≤ 1 ↔ x ∈ convexHull ℝ (range v)
      have hc : Continuous (fun w : Fin (m + 1) → ℝ => ‖x - ∑ i, w i • v i‖) :=
        (continuous_const.sub (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).smul continuous_const)).norm
      have hK := isCompact_stdSimplex ℝ (Fin (m + 1))
      obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hn hc.continuousOn
      have hv : sInf ((fun w : Fin (m + 1) → ℝ => ‖x - ∑ i, w i • v i‖) ''
          stdSimplex ℝ (Fin (m + 1))) = ‖x - ∑ i, w i • v i‖ := by
        apply le_antisymm (csInf_le (hK.bddBelow_image hc.continuousOn) ⟨w, hw, rfl⟩)
        apply le_csInf (hn.image _)
        rintro _ ⟨u, hu, rfl⟩
        exact hmin hu
      rw [vertexFunction, if_neg (Nat.succ_ne_zero _), hv, ← simplex_image]
      constructor
      · intro h
        have hzero : ‖x - ∑ i, w i • v i‖ = 0 := by
          linarith [norm_nonneg (x - ∑ i, w i • v i)]
        exact ⟨w, hw, (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm⟩
      · rintro ⟨u, hu, rfl⟩
        have hh : ‖(∑ i, u i • v i) - ∑ i, w i • v i‖ ≤
            ‖(∑ i, u i • v i) - ∑ i, u i • v i‖ := hmin hu
        simp only [sub_self, norm_zero] at hh
        linarith
  · intro m n a b
    ext x
    change halfspaceFunction a b x ≤ 1 ↔ ∀ i, (∑ j, a i j * x j) ≤ b i
    unfold halfspaceFunction
    split_ifs with h
    · rw [add_le_iff_nonpos_right, Finset.sup'_le_iff]
      simp [sub_nonpos]
    · simp only [le_refl, true_iff]
      intro i
      exact (h ⟨i, Finset.mem_univ _⟩).elim
