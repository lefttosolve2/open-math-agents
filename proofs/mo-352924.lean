import OMAStatements.S_mo_352924

/-
Crux: For every n : ℕ and S : Finset (Fin n → ℝ), let C be the pointed
cone hull of S. If for every v ∈ C, membership of -v in C implies v = 0,
then there exists T : Finset (Fin n → ℝ) with T ⊆ S and hull T = C
such that for every v ∈ T, v ≠ 0 and the hull of {v} is a face of C.
-/

open OMA.S_mo_352924

private theorem ray_face_of_irredundant {n : ℕ} {U : Set (Fin n → ℝ)}
    {v : Fin n → ℝ} (hv : v ∉ PointedCone.hull ℝ U)
    (hstrong : ∀ w ∈ PointedCone.hull ℝ (insert v U),
      -w ∈ PointedCone.hull ℝ (insert v U) → w = 0) :
    (PointedCone.hull ℝ {v}).IsFaceOf (PointedCone.hull ℝ (insert v U)) := by
  have hvne : v ≠ 0 := by
    rintro rfl
    exact hv (Submodule.zero_mem _)
  have hsub : PointedCone.hull ℝ U ≤ PointedCone.hull ℝ (insert v U) :=
    Submodule.span_mono (Set.subset_insert v U)
  have hvC : v ∈ PointedCone.hull ℝ (insert v U) :=
    Submodule.subset_span (Set.mem_insert v U)
  refine PointedCone.IsFaceOf.of_mem_of_add_mem_left (Submodule.span_le.mpr ?_) ?_
  · rw [Set.singleton_subset_iff]
    exact hvC
  · intro x y hx hy hxy
    obtain ⟨a, x', hx', hax⟩ := Submodule.mem_span_insert.mp hx
    obtain ⟨b, y', hy', hby⟩ := Submodule.mem_span_insert.mp hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxy
    change x = (a : ℝ) • v + x' at hax
    change y = (b : ℝ) • v + y' at hby
    change (c : ℝ) • v = x + y at hc
    let d : ℝ := (c : ℝ) - (a : ℝ) - (b : ℝ)
    have hsum : d • v = x' + y' := by
      dsimp [d]
      rw [sub_smul, sub_smul, hc, hax, hby]
      abel
    have hmem : d • v ∈ PointedCone.hull ℝ U := by
      rw [hsum]
      exact Submodule.add_mem _ hx' hy'
    have hd : d = 0 := by
      rcases lt_trichotomy d 0 with hneg | hzero | hpos
      · have hnegmem : -(d • v) ∈ PointedCone.hull ℝ (insert v U) := by
          rw [← neg_smul]
          exact (PointedCone.hull ℝ (insert v U)).smul_mem (neg_nonneg.mpr hneg.le) hvC
        exact ((smul_eq_zero.mp (hstrong _ (hsub hmem) hnegmem)).resolve_right hvne)
      · exact hzero
      · have hinv := (PointedCone.hull ℝ U).smul_mem (inv_nonneg.mpr hpos.le) hmem
        have hvD : v ∈ PointedCone.hull ℝ U := by
          simpa only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] using hinv
        exact (hv hvD).elim
    have hsumzero : x' + y' = 0 := by
      simpa only [hd, zero_smul] using hsum.symm
    have hxzero : x' = 0 := hstrong _ (hsub hx') (by
      rw [← eq_neg_of_add_eq_zero_right hsumzero]
      exact hsub hy')
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    change (a : ℝ) • v = x
    simpa only [hxzero, add_zero] using hax.symm

private theorem hull_has_ray_generators (n : ℕ) (S : Finset (Fin n → ℝ))
    (hstrong : ∀ v ∈ PointedCone.hull ℝ (S : Set (Fin n → ℝ)),
      -v ∈ PointedCone.hull ℝ (S : Set (Fin n → ℝ)) → v = 0) :
    ∃ T : Finset (Fin n → ℝ), T ⊆ S ∧
      PointedCone.hull ℝ (T : Set (Fin n → ℝ)) =
        PointedCone.hull ℝ (S : Set (Fin n → ℝ)) ∧
      ∀ v ∈ T, v ≠ 0 ∧
        (PointedCone.hull ℝ {v}).IsFaceOf (PointedCone.hull ℝ (S : Set (Fin n → ℝ))) := by
  classical
  revert hstrong
  refine Finset.strongInductionOn S ?_
  intro S ih hstrong
  by_cases hredundant : ∃ v ∈ S, v ∈ PointedCone.hull ℝ (↑(S.erase v) : Set (Fin n → ℝ))
  · obtain ⟨v, hv, hvErase⟩ := hredundant
    have herase : PointedCone.hull ℝ (↑(S.erase v) : Set (Fin n → ℝ)) =
        PointedCone.hull ℝ (S : Set (Fin n → ℝ)) := by
      apply le_antisymm
      · exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.erase_subset v S))
      · apply Submodule.span_le.mpr
        intro w hw
        by_cases hwv : w = v
        · subst w
          exact hvErase
        · exact Submodule.subset_span (Finset.mem_erase.mpr ⟨hwv, hw⟩)
    obtain ⟨T, hTS, hT, hface⟩ := ih (S.erase v) (Finset.erase_ssubset hv) (by
      rw [herase]
      exact hstrong)
    rw [herase] at hT hface
    exact ⟨T, hTS.trans (Finset.erase_subset v S), hT, hface⟩
  · refine ⟨S, Finset.Subset.refl S, rfl, ?_⟩
    intro v hv
    have hirred : v ∉ PointedCone.hull ℝ (↑(S.erase v) : Set (Fin n → ℝ)) :=
      fun h => hredundant ⟨v, hv, h⟩
    refine ⟨fun hvzero => hirred (hvzero.symm ▸ Submodule.zero_mem _), ?_⟩
    have hinsert : (S : Set (Fin n → ℝ)) = insert v ↑(S.erase v) := by
      rw [← Finset.coe_insert, Finset.insert_erase hv]
    rw [hinsert] at hstrong ⊢
    exact ray_face_of_irredundant hirred hstrong

theorem OMA.solution : type_of% @OMA.S_mo_352924.main := by
  classical
  intro n fan σ hcenter
  obtain ⟨hσ, v, hv, hvσ, _⟩ := hcenter
  obtain ⟨generators, hgen⟩ := fan.integral_generators σ hσ
  let S := generators.image latticeVector
  have hS : σ = PointedCone.hull ℝ (S : Set (Fin n → ℝ)) := by
    simpa [S] using hgen
  obtain ⟨T, _, hT, hray⟩ := hull_has_ray_generators n S (by
    rw [← hS]
    exact fan.strongly_convex σ hσ)
  rw [← hS] at hT hray
  let ray : (Fin n → ℝ) → Cone n := fun w => PointedCone.hull ℝ {w}
  have hTne : T.Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    have hbot : σ = ⊥ := by
      simp only [← hT, hempty, Finset.coe_empty, PointedCone.hull, Submodule.span_empty]
    have hzero : latticeVector v = 0 := by
      rwa [hbot, Submodule.mem_bot] at hvσ
    apply hv
    funext i
    have hi : (v i : ℝ) = 0 := congrFun hzero i
    exact_mod_cast hi
  refine ⟨T.image ray, hTne.image ray, ?_, hσ, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hρ
    exact ⟨fan.faces_mem hσ (hray w hw).2, w, (hray w hw).1, rfl⟩
  · intro ρ hρ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hρ
    exact (hray w hw).2.le
  · intro τ _ hτσ hcontain
    apply le_antisymm hτσ
    rw [← hT]
    apply Submodule.span_le.mpr
    intro w hw
    have hmem : w ∈ ray w := Submodule.subset_span (Set.mem_singleton w)
    exact hcontain (ray w) (Finset.mem_image_of_mem ray hw) hmem
