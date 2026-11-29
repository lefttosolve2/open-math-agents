import OMAStatements.S_mo_275941

theorem OMA.solution : type_of% @OMA.S_mo_275941.main := by
  intro n k x z hli
  rintro ⟨S, T, _hS, _hzS, hTopen, hczT, hsurj⟩
  have hmem_span : ∀ z' : Fin n → ℝ,
      OMA.S_mo_275941.combination x z' ∈ Submodule.span ℝ (Set.range x) := by
    intro z'
    unfold OMA.S_mo_275941.combination
    refine Submodule.sum_mem _ fun j _ => ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hz_not_mem : z ∉ Submodule.span ℝ (Set.range x) := by
    have hli_not := hli.notMem_span_image (s := {Fin.last (k + 1)}ᶜ) (x := Fin.last (k + 1)) (by simp)
    have hsnoc : @Fin.snoc (k + 1) (fun _ => Fin n → ℝ) x z (Fin.last (k + 1)) = z := by
      simp [Fin.snoc]
    rw [hsnoc] at hli_not
    have himg : Fin.snoc x z '' {Fin.last (k + 1)}ᶜ = Set.range x := by
      ext v
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        exact ⟨q, by simp⟩
      · rintro ⟨q, rfl⟩
        refine ⟨q.castSucc, Fin.castSucc_ne_last q, by simp⟩
    rwa [himg] at hli_not
  have hznz : z ≠ 0 := by
    intro h0
    rw [h0] at hz_not_mem
    exact hz_not_mem (Submodule.zero_mem _)
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hTopen (OMA.S_mo_275941.combination x z) hczT
  let δ : ℝ := r / (2 * ‖z‖)
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hznz
  have hδpos : 0 < δ := div_pos hrpos (by positivity)
  let target : Fin n → ℝ := OMA.S_mo_275941.combination x z + δ • z
  have htargetT : target ∈ T := by
    apply hrball
    rw [Metric.mem_ball, dist_eq_norm, show target - OMA.S_mo_275941.combination x z = δ • z by
      simp [target], norm_smul, Real.norm_of_nonneg (le_of_lt hδpos)]
    dsimp [δ]
    have : r / (2 * ‖z‖) * ‖z‖ = r / 2 := by field_simp
    rw [this]
    linarith
  obtain ⟨z', _, hz'eq⟩ := hsurj htargetT
  have hdiff : δ • z ∈ Submodule.span ℝ (Set.range x) := by
    have h1 : δ • z = OMA.S_mo_275941.combination x z' - OMA.S_mo_275941.combination x z := by
      rw [hz'eq]
      simp [target]
    rw [h1]
    exact Submodule.sub_mem _ (hmem_span z') (hmem_span z)
  have hzmem : z ∈ Submodule.span ℝ (Set.range x) := by
    have h2 : δ⁻¹ • (δ • z) ∈ Submodule.span ℝ (Set.range x) :=
      Submodule.smul_mem _ _ hdiff
    rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hδpos), one_smul] at h2
  exact hz_not_mem hzmem
