import OMAStatements.S_mo_228315
import Mathlib

-- Problem: mo-228315
-- Upstream: https://mathoverflow.net/questions/228315
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_228315

theorem OMA.solution : type_of% @OMA.S_mo_228315.main := by
  classical
  intro k _ X Y _ _ πX πY _ _ hX hY f U g hcomm _ hfinite x hx
  let r := g.hom ∣_ U
  let F := pullback r x
  let s : F ⟶ Spec (CommRingCat.of k) := pullback.snd r x
  let j : F ⟶ Y := pullback.fst r x ≫ (g.hom ⁻¹ᵁ U).ι ≫ g.domain.ι
  have : IsFinite r := hfinite
  have : IsFinite s := inferInstanceAs (IsFinite (pullback.snd r x))
  have : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id (U.ι ≫ πX) x hx
  have : Y.IsSeparated := hY.separated
  have hbase : j ≫ πY = s := by
    calc
      j ≫ πY = pullback.fst r x ≫ r ≫ U.ι ≫ πX := by
        dsimp only [j, r]
        simp only [Category.assoc, morphismRestrict_ι_assoc, hcomm]
      _ = pullback.snd r x ≫ x ≫ U.ι ≫ πX := by
        rw [← Category.assoc, pullback.condition]
        simp only [Category.assoc]
      _ = s := by rw [hx, Category.comp_id]
  have : IsFinite (j ≫ πY) := hbase ▸ ‹IsFinite s›
  have : IsFinite j := IsFinite.of_comp j πY
  have : IsArtinianScheme F :=
    { toIsLocallyArtinian := IsLocallyArtinian.of_locallyQuasiFinite s
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace s }
  have hinj : Function.Injective j :=
    (g.domain.ι.isOpenEmbedding.injective.comp
      ((g.hom ⁻¹ᵁ U).ι.isOpenEmbedding.injective.comp
        (pullback.fst r x).isClosedEmbedding.injective))
  let e : F ↪ ClosedPoint Y :=
    ⟨fun p ↦ ⟨j p, by
      simpa only [Set.image_singleton] using j.isClosedMap ({p} : Set F) isClosed_singleton⟩,
      fun _ _ h ↦ by
        apply hinj
        exact congrArg (fun q : ClosedPoint Y ↦ q.val) h⟩
  let w : F →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun p ↦ (localLength F p : ℤ))
  refine ⟨w.embDomain e, ?_, ?_⟩
  · intro p
    exact ⟨e p, rfl, Finsupp.embDomain_apply_self e w p⟩
  · intro q hq
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨p, hp⟩
    exact hq ⟨p, congrArg Subtype.val hp⟩
