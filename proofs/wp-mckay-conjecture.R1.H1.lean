import OMAReductions.R_wp_mckay_conjecture_R1

theorem OMA.solution : OMA.R_wp_mckay_conjecture_R1.H1 := by
  have simple_res :
      ∀ {G₁ G₂ : Type} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (V : FDRep ℂ G₂),
        CategoryTheory.Simple V →
          CategoryTheory.Simple
            ((Action.res (FGModuleCat ℂ) e.toMonoidHom).obj V) := by
    intro G₁ G₂ _ _ e V hV
    let E := Action.resEquiv (FGModuleCat ℂ) e
    have hfun : E.functor = Action.res (FGModuleCat ℂ) e.toMonoidHom :=
      Action.resEquiv_functor (FGModuleCat ℂ) e
    rw [← hfun]
    refine CategoryTheory.Simple.mk fun {Y} f hf => ?_
    let g : Quiver.Hom (E.inverse.obj Y) V :=
      CategoryTheory.CategoryStruct.comp (E.inverse.map f) (E.unitIso.inv.app V)
    have hg_mono : CategoryTheory.Mono g := CategoryTheory.mono_comp _ _
    have hiff : CategoryTheory.IsIso g ↔ g ≠ 0 :=
      CategoryTheory.Simple.mono_isIso_iff_nonzero g
    have hiso : CategoryTheory.IsIso f ↔ CategoryTheory.IsIso g := by
      constructor
      · intro _
        infer_instance
      · intro _
        have h1 : CategoryTheory.IsIso (E.inverse.map f) := by
          have : E.inverse.map f = CategoryTheory.CategoryStruct.comp g (E.unitIso.hom.app V) := by
            simp [g]
          rw [this]
          infer_instance
        exact CategoryTheory.isIso_of_reflects_iso f E.inverse
    have hzero : f ≠ 0 ↔ g ≠ 0 := by
      rw [ne_eq, ne_eq, not_iff_not]
      constructor
      · intro hf0
        have hmap0 : E.inverse.map f = 0 := by
          apply Action.Hom.ext
          change f.hom = (0 : Quiver.Hom (E.inverse.obj Y) (E.inverse.obj (E.functor.obj V))).hom
          rw [hf0]
          rfl
        simp [g, hmap0]
      · intro hg0
        have hmap0 : E.inverse.map f = 0 := by
          have : E.inverse.map f = CategoryTheory.CategoryStruct.comp g (E.unitIso.hom.app V) := by
            simp [g]
          rw [this, hg0, CategoryTheory.Limits.zero_comp]
        apply Action.Hom.ext
        change (E.inverse.map f).hom =
          (0 : Quiver.Hom Y (E.functor.obj V)).hom
        rw [hmap0]
        rfl
    exact hiso.trans (hiff.trans hzero.symm)
  have p'Count_congr :
      ∀ {G₁ G₂ : Type} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (p : ℕ),
        OMA.S_wp_mckay_conjecture.p'Count G₁ p = OMA.S_wp_mckay_conjecture.p'Count G₂ p := by
    intro G₁ G₂ _ _ e p
    unfold OMA.S_wp_mckay_conjecture.p'Count
    let pull : (G₂ → ℂ) → (G₁ → ℂ) := fun χ g => χ (e g)
    have hpull_inj : Function.Injective pull := by
      intro χ₁ χ₂ h
      funext x
      have hx := congr_fun h (e.symm x)
      simpa [pull] using hx
    have himg :
        pull '' {χ : G₂ → ℂ | ∃ V : FDRep ℂ G₂, CategoryTheory.Simple V ∧
          V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V} =
        {χ : G₁ → ℂ | ∃ V : FDRep ℂ G₁, CategoryTheory.Simple V ∧
          V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V} := by
      ext χ
      constructor
      · rintro ⟨χ₂, ⟨V, hV, rfl, hdim⟩, rfl⟩
        refine ⟨(Action.res (FGModuleCat ℂ) e.toMonoidHom).obj V,
          simple_res e V hV, ?_, hdim⟩
        rfl
      · rintro ⟨V, hV, rfl, hdim⟩
        refine ⟨FDRep.character ((Action.res (FGModuleCat ℂ) e.symm.toMonoidHom).obj V),
          ⟨(Action.res (FGModuleCat ℂ) e.symm.toMonoidHom).obj V,
            simple_res e.symm V hV, rfl, hdim⟩, ?_⟩
        funext g
        change V.character (e.symm (e g)) = V.character g
        simp
    rw [← himg]
    exact Set.ncard_image_of_injective _ hpull_inj
  intro h G _ _ p _ P
  by_cases hN : (P : Subgroup G).Normal
  · have htop : Subgroup.normalizer (P : Set G) = ⊤ :=
      (Subgroup.normalizer_eq_top_iff).2 hN
    let e : ↥(Subgroup.normalizer (P : Set G)) ≃* G :=
      (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact (p'Count_congr e p).symm
  · have hpG : p ∣ Nat.card G := by
      by_contra hndvd
      have hcardP : Nat.card ↥(P : Subgroup G) = 1 := by
        rw [P.card_eq_multiplicity]
        have hfac : (Nat.card G).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hndvd
        rw [hfac, pow_zero]
      have hsub : Subsingleton ↥(P : Subgroup G) :=
        (Nat.card_eq_one_iff_unique.mp hcardP).1
      have hbot : (P : Subgroup G) = ⊥ := by
        ext x
        simp only [Subgroup.mem_bot]
        constructor
        · intro hx
          exact congr_arg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (1 : ↥(P : Subgroup G)))
        · rintro rfl
          exact (P : Subgroup G).one_mem
      have hnorm : (P : Subgroup G).Normal := by
        rw [hbot]
        infer_instance
      exact hN hnorm
    have h3 : 3 ≤ Nat.card G := by
      by_contra hlt
      have hle2 : Nat.card G ≤ 2 := by omega
      have hnorm : (P : Subgroup G).Normal := by
        refine ⟨fun x hx g => ?_⟩
        by_cases hg1 : g = 1
        · subst hg1; simpa using hx
        · by_cases hx1 : x = 1
          · subst hx1; simp
          · have hgx : g = x := by
              by_contra hne
              classical
              let _ : Fintype G := Fintype.ofFinite G
              have hcard_le : Fintype.card G ≤ 2 := by
                rwa [← Nat.card_eq_fintype_card]
              have hsub : ({1, g, x} : Finset G) ⊆ Finset.univ := Finset.subset_univ _
              have hcard3 : ({1, g, x} : Finset G).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simpa using hne
                · simp [Ne.symm hg1, Ne.symm hx1]
              have := Finset.card_le_card hsub
              rw [hcard3, Finset.card_univ] at this
              omega
            subst hgx
            simpa using hx
      exact hN hnorm
    let n := Nat.card G
    let eFin : G ≃ Fin n := Finite.equivFin G
    let permCongrMul : Equiv.Perm G ≃* Equiv.Perm (Fin n) :=
      { toEquiv := Equiv.permCongr eFin
        map_mul' := fun σ τ => Equiv.permCongr_mul eFin σ τ }
    let φ : G →* Equiv.Perm (Fin n) :=
      permCongrMul.toMonoidHom.comp (MulAction.toPermHom G G)
    have hφ_inj : Function.Injective φ := by
      intro g₁ g₂ hEq
      have h1 : MulAction.toPermHom G G g₁ = MulAction.toPermHom G G g₂ :=
        permCongrMul.injective hEq
      have h2 := congr_arg (fun σ : Equiv.Perm G => σ 1) h1
      simpa using h2
    let H : Subgroup (Equiv.Perm (Fin n)) := φ.range
    let e : G ≃* H :=
      MulEquiv.ofBijective φ.rangeRestrict
        ⟨fun a b hab => hφ_inj (congr_arg Subtype.val hab), φ.rangeRestrict_surjective⟩
    let Psub : Subgroup H := (P : Subgroup G).map e.toMonoidHom
    have hPsub_pgrp : IsPGroup p ↥Psub :=
      P.isPGroup'.map e.toMonoidHom
    let P' : Sylow p H :=
      { toSubgroup := Psub
        isPGroup' := hPsub_pgrp
        is_maximal' := fun {Q} hQ hle => by
          let Q₀ : Subgroup G := Q.map e.symm.toMonoidHom
          have hQ₀_pgrp : IsPGroup p ↥Q₀ := hQ.map e.symm.toMonoidHom
          have hPle : (P : Subgroup G) ≤ Q₀ := by
            intro g hg
            refine ⟨e g, hle ⟨g, hg, rfl⟩, ?_⟩
            simp
          have hQ₀_eq : Q₀ = (P : Subgroup G) := P.is_maximal' hQ₀_pgrp hPle
          ext x
          constructor
          · intro hx
            have hmem : e.symm x ∈ Q₀ := ⟨x, hx, rfl⟩
            rw [hQ₀_eq] at hmem
            exact ⟨e.symm x, hmem, by simp⟩
          · intro hx
            exact hle hx }
    have hpH : p ∣ Nat.card H := by
      rwa [Nat.card_congr e.toEquiv.symm]
    have hN' : ¬ (P' : Subgroup H).Normal := by
      intro hnorm'
      apply hN
      refine ⟨fun x hx g => ?_⟩
      have hx' : e x ∈ (P' : Subgroup H) := ⟨x, hx, rfl⟩
      have hconj := hnorm'.conj_mem (e x) hx' (e g)
      rcases hconj with ⟨y, hy, hyEq⟩
      have hy_eq : y = g * x * g⁻¹ := by
        apply e.injective
        simpa [map_mul, map_inv] using hyEq
      rwa [← hy_eq]
    have hnorm_map :
        (Subgroup.normalizer (P : Set G)).map e.toMonoidHom =
          Subgroup.normalizer (P' : Set H) := by
      ext y
      constructor
      · rintro ⟨g, hg, rfl⟩
        change ∀ n : G, n ∈ (P : Set G) ↔ g * n * g⁻¹ ∈ (P : Set G) at hg
        change ∀ m : H, m ∈ (P' : Set H) ↔ e g * m * (e g)⁻¹ ∈ (P' : Set H)
        intro m
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx' : g * x * g⁻¹ ∈ (P : Set G) := (hg x).1 hx
          exact ⟨g * x * g⁻¹, hx', by simp [map_mul, map_inv]⟩
        · rintro ⟨z, hz, hzEq⟩
          change e z = e g * m * (e g)⁻¹ at hzEq
          have hmul : e (g⁻¹ * z * g) = m := by
            calc e (g⁻¹ * z * g) = (e g)⁻¹ * e z * e g := by simp [map_mul, map_inv]
              _ = (e g)⁻¹ * (e g * m * (e g)⁻¹) * e g := by rw [hzEq]
              _ = m := by group
          have hmem : g⁻¹ * z * g ∈ (P : Set G) := by
            have := (hg (g⁻¹ * z * g)).2
            apply this
            simpa [mul_assoc] using hz
          exact ⟨g⁻¹ * z * g, hmem, hmul⟩
      · intro hy
        refine ⟨e.symm y, ?_, by simp⟩
        change ∀ m : H, m ∈ (P' : Set H) ↔ y * m * y⁻¹ ∈ (P' : Set H) at hy
        change ∀ x : G, x ∈ (P : Set G) ↔ e.symm y * x * (e.symm y)⁻¹ ∈ (P : Set G)
        intro x
        constructor
        · intro hx
          have h1 : y * e x * y⁻¹ ∈ (P' : Set H) := (hy (e x)).1 ⟨x, hx, rfl⟩
          rcases h1 with ⟨z, hz, hzEq⟩
          have hz_eq : z = e.symm y * x * (e.symm y)⁻¹ := by
            apply e.injective
            simpa [map_mul, map_inv] using hzEq
          rwa [← hz_eq]
        · intro hx
          have h1 : y * e x * y⁻¹ ∈ (P' : Set H) :=
            ⟨e.symm y * x * (e.symm y)⁻¹, hx, by simp [map_mul, map_inv]⟩
          have h2 : e x ∈ (P' : Set H) := (hy (e x)).2 h1
          rcases h2 with ⟨z, hz, hzEq⟩
          rwa [← e.injective hzEq]
    let eN : ↥(Subgroup.normalizer (P : Set G)) ≃* ↥(Subgroup.normalizer (P' : Set H)) :=
      (e.subgroupMap (Subgroup.normalizer (P : Set G))).trans (MulEquiv.subgroupCongr hnorm_map)
    calc OMA.S_wp_mckay_conjecture.p'Count G p
        = OMA.S_wp_mckay_conjecture.p'Count H p := p'Count_congr e p
      _ = OMA.S_wp_mckay_conjecture.p'Count (Subgroup.normalizer (P' : Set H)) p :=
          h n H p P' h3 hpH hN'
      _ = OMA.S_wp_mckay_conjecture.p'Count (Subgroup.normalizer (P : Set G)) p :=
          (p'Count_congr eN p).symm
