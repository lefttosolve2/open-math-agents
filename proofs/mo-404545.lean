import OMAStatements.S_mo_404545
import Mathlib

/-!
Each part is elementary. The derivative of `F` at `q` is computed coordinatewise
(`hasFDerivAt_pi'`): it sends `h` to `![h 0, h 1, h 2, h 3, 2 * q 2 * h 2]`, whose range is
spanned by the four generators of `Sigma₁ ⊔ Sigma₂`. Ranks come from `finrank_span_eq_card`,
the intersection and orthogonality from coordinates. `Sigma₁` ignores its argument; for the
last part the third coordinate of `γ` has zero derivative on `[0, 1]`, so it stays `0`.
-/

open OMA.S_mo_404545 in
theorem OMA.solution : type_of% @OMA.S_mo_404545.main := by
  let p : Fin 4 → (H →L[ℝ] ℝ) := fun j => ContinuousLinearMap.proj j
  have hrk : ∀ a b : G, LinearIndependent ℝ ![a, b] →
      Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set G)) = 2 := by
    intro a b h
    have := finrank_span_eq_card h
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Fintype.card_fin] at this
    exact this
  have hF : ∀ q : H, fderiv ℝ F q =
      ContinuousLinearMap.pi ![p 0, p 1, p 2, p 3, (2 * q 2) • p 2] := by
    intro q
    apply HasFDerivAt.fderiv
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · exact (p 0).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h => by simp [p])
    · exact (p 1).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h => by simp [p])
    · exact (p 2).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h => by simp [p])
    · exact (p 3).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun h => by simp [p])
    · exact ((p 2).hasFDerivAt.pow 2).congr_fderiv
        (ContinuousLinearMap.ext fun h => by simp [p])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 4)
    · exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 4)
    · exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4)
    · exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (3 : Fin 4)
    · exact (contDiff_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4)).pow 2
  · refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 5)
    · exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 5)
    · exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 5)
    · exact contDiff_apply (𝕜 := ℝ) (E := ℝ) (3 : Fin 5)
  · intro q
    funext i
    fin_cases i <;> rfl
  · exact ⟨0, by funext i; fin_cases i <;> simp [F]⟩
  · refine ⟨F ![0, 0, 1, 0], ⟨_, rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    have h2 := congrFun hq 2
    have h4 := congrFun hq 4
    simp [F] at h2 h4
    nlinarith [h2, h4]
  · intro q
    have hL : ∀ h : H, fderiv ℝ F q h = h 0 • coordVec 0 + h 1 • coordVec 1 +
        (h 2 • (coordVec 2 + (2 * F q 2) • coordVec 4) + h 3 • coordVec 3) := by
      intro h
      rw [hF]
      ext j
      fin_cases j <;> simp [p, coordVec, F]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Module.finrank ℝ (Submodule.span ℝ {coordVec 0, coordVec 1}) = 2
      apply hrk
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [coordVec] at h0 h1
      exact ⟨h0, h1⟩
    · show Module.finrank ℝ (Submodule.span ℝ
        {coordVec 2 + (2 * F q 2) • coordVec 4, coordVec 3}) = 2
      apply hrk
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 2
      have h1 := congrFun h 3
      simp [coordVec] at h0 h1
      exact ⟨h0, h1⟩
    · rw [eq_bot_iff]
      intro w hw
      rw [Submodule.mem_inf] at hw
      obtain ⟨h1, h2⟩ := hw
      simp only [Sigma₁, Sigma₂] at h1 h2
      rw [Submodule.mem_span_pair] at h1 h2
      obtain ⟨s, t, rfl⟩ := h1
      obtain ⟨s', t', h⟩ := h2
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp [coordVec] at e0 e1
      have hs : s = 0 := by linarith
      have ht : t = 0 := by linarith
      rw [Submodule.mem_bot]
      simp [hs, ht]
    · apply le_antisymm
      · rintro _ ⟨h, rfl⟩
        show fderiv ℝ F q h ∈ _
        rw [hL]
        exact Submodule.add_mem_sup
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
      · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro x (rfl | rfl)
          · exact ⟨Pi.single 0 1, by show fderiv ℝ F q _ = _; rw [hL]; simp⟩
          · exact ⟨Pi.single 1 1, by show fderiv ℝ F q _ = _; rw [hL]; simp⟩
        · rintro x (rfl | rfl)
          · exact ⟨Pi.single 2 1, by show fderiv ℝ F q _ = _; rw [hL]; simp⟩
          · exact ⟨Pi.single 3 1, by show fderiv ℝ F q _ = _; rw [hL]; simp⟩
    · intro u hu v hv
      simp only [Sigma₁, Sigma₂] at hu hv
      rw [Submodule.mem_span_pair] at hu hv
      obtain ⟨s, t, rfl⟩ := hu
      obtain ⟨s', t', rfl⟩ := hv
      simp [dot, Fin.sum_univ_five, coordVec]
  · intro γ _ _ _ _ t _
    rfl
  · intro γ hγ h0 _ hder t ht
    have hdiff : DifferentiableOn ℝ γ (Set.Icc 0 1) := hγ.differentiableOn (by simp)
    have hc : DifferentiableOn ℝ (fun s => γ s 2) (Set.Icc 0 1) := differentiableOn_pi.mp hdiff 2
    have hz : ∀ s ∈ Set.Ico (0 : ℝ) 1, derivWithin (fun s => γ s 2) (Set.Icc 0 1) s = 0 := by
      intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hs
      have h1 := hasDerivWithinAt_pi.mp (hdiff s hs').hasDerivWithinAt 2
      rw [h1.derivWithin ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) s hs')]
      have hm := hder s hs'
      simp only [Sigma₁] at hm
      rw [Submodule.mem_span_pair] at hm
      obtain ⟨a, b, hab⟩ := hm
      rw [← hab]
      simp [coordVec]
    have h2 : γ t 2 = 0 := (constant_of_derivWithin_zero hc hz t ht).trans (by simp [h0])
    simp only [Sigma₂, h2, Pi.zero_apply]
