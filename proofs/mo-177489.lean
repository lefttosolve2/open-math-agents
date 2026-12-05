import OMAStatements.S_mo_177489

namespace OMA.P_mo_177489

open OMA.S_mo_177489 CategoryTheory
open scoped InnerProductSpace

private abbrev H0 : Type := lp (fun _ : ℕ => ℂ) 2

private lemma H0_not_finiteDimensional : ¬ FiniteDimensional ℂ H0 := by
  intro hfin
  have hli : LinearIndependent ℂ (fun n : ℕ => (lp.single 2 n (1 : ℂ) : H0)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hval := congrArg (fun x : H0 => x i) hg
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] at hval
    have hterm : ∀ j ∈ s, g j * (lp.single 2 j (1 : ℂ) : H0) i = if j = i then g i else 0 := by
      intro j _
      by_cases hji : j = i
      · subst hji
        simp [lp.single_apply]
      · simp [lp.single_apply, hji, Ne.symm hji]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i, if_pos hi] at hval
    exact hval
  have hcard := Cardinal.lift_le.mp (hli.cardinal_lift_le_rank)
  have hlt : Module.rank ℂ H0 < Cardinal.aleph0 := Module.rank_lt_aleph0 ℂ H0
  have hnat : Cardinal.mk ℕ = Cardinal.aleph0 := Cardinal.mk_nat
  rw [hnat] at hcard
  exact not_le_of_gt hlt hcard

theorem solution : type_of% @OMA.S_mo_177489.main := by
  let L : H0 → H0 → (H0 →L[ℂ] H0) := fun x y =>
    (InnerProductSpace.toDual ℂ H0 y).smulRight x
  have hL_apply : ∀ x y z : H0, L x y z = ⟪y, z⟫_ℂ • x := fun x y z => by
    simp [L, InnerProductSpace.toDual_apply_apply]
  let e0 : H0 := lp.single 2 0 (1 : ℂ)
  have he0_inner : ⟪e0, e0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    have hnorm : ‖e0‖ = 1 := by
      simp [e0, lp.norm_single]
    rw [hnorm]
    simp
  refine ⟨H0, inferInstance, inferInstance, inferInstance, L, hL_apply, ?_, ?_, ?_⟩
  · intro T hT
    apply ContinuousLinearMap.ext
    intro x
    have h0 := DFunLike.congr_fun (hT x e0) e0
    change T (L x e0 e0) = (0 : H0 →L[ℂ] H0) e0 at h0
    rw [hL_apply, he0_inner, one_smul, zero_apply] at h0
    exact h0
  · intro c hc
    have h0 := hc e0 e0
    rw [he0_inner, mul_one] at h0
    exact h0
  · rintro ⟨E⟩
    let R : Type := H0 →L[ℂ] H0
    let I : Submodule R R :=
      { carrier := {T : R | FiniteDimensional ℂ (LinearMap.range T.toLinearMap)}
        zero_mem' := by
          change FiniteDimensional ℂ (LinearMap.range (0 : R).toLinearMap)
          have h0 : LinearMap.range (0 : R).toLinearMap = ⊥ := by
            ext v
            simp
          rw [h0]
          infer_instance
        add_mem' := fun {S T} hS hT => by
          change FiniteDimensional ℂ (LinearMap.range (S + T).toLinearMap)
          have hle : LinearMap.range (S + T).toLinearMap ≤
              LinearMap.range S.toLinearMap ⊔ LinearMap.range T.toLinearMap := by
            rintro _ ⟨v, rfl⟩
            exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
          let _ : FiniteDimensional ℂ (LinearMap.range S.toLinearMap) := hS
          let _ : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := hT
          exact Submodule.finiteDimensional_of_le hle
        smul_mem' := fun S {T} hT => by
          change FiniteDimensional ℂ (LinearMap.range (S * T).toLinearMap)
          let _ : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := hT
          have heq : LinearMap.range (S * T).toLinearMap =
              Submodule.map S.toLinearMap (LinearMap.range T.toLinearMap) := by
            ext v
            constructor
            · rintro ⟨u, rfl⟩
              exact ⟨T u, ⟨u, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
              exact ⟨u, rfl⟩
          rw [heq]
          infer_instance }
    let ι : ModuleCat.of R I ⟶ ModuleCat.of R R := ModuleCat.ofHom I.subtype
    have hι_mono : Mono ι := (ModuleCat.mono_iff_injective ι).mpr Subtype.val_injective
    have hsplit_C : ∀ {X Y : ModuleCat.{0} ℂ} (f : X ⟶ Y), Mono f →
        ∃ g : Y ⟶ X, f ≫ g = 𝟙 X := by
      intro X Y f hf
      have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range f.hom)
      let proj : Y →ₗ[ℂ] LinearMap.range f.hom := Submodule.projectionOnto _ _ hW
      let e : X ≃ₗ[ℂ] LinearMap.range f.hom := LinearEquiv.ofInjective f.hom hinj
      refine ⟨ModuleCat.ofHom (e.symm.toLinearMap.comp proj), ?_⟩
      ext x
      change e.symm (proj (f.hom x)) = x
      have hproj : proj (f.hom x) = ⟨f.hom x, ⟨x, rfl⟩⟩ :=
        Submodule.projectionOnto_apply_left hW ⟨f.hom x, ⟨x, rfl⟩⟩
      rw [hproj]
      exact e.symm_apply_apply x
    have hι_split : ∃ r : ModuleCat.of R R ⟶ ModuleCat.of R I, ι ≫ r = 𝟙 (ModuleCat.of R I) := by
      let _ : Mono ι := hι_mono
      have hmono_inv : Mono (E.inverse.map ι) := inferInstance
      obtain ⟨g, hg⟩ := hsplit_C (E.inverse.map ι) hmono_inv
      refine ⟨E.counitIso.inv.app _ ≫ E.functor.map g ≫ E.counitIso.hom.app _, ?_⟩
      calc
        ι ≫ E.counitIso.inv.app _ ≫ E.functor.map g ≫ E.counitIso.hom.app _
            = (ι ≫ E.counitIso.inv.app _) ≫ E.functor.map g ≫ E.counitIso.hom.app _ := by
              simp [Category.assoc]
        _ = (E.counitIso.inv.app _ ≫ E.functor.map (E.inverse.map ι)) ≫
              E.functor.map g ≫ E.counitIso.hom.app _ := by
              have hnat := E.counitIso.inv.naturality ι
              dsimp at hnat
              rw [hnat]
        _ = E.counitIso.inv.app _ ≫ E.functor.map (E.inverse.map ι ≫ g) ≫
              E.counitIso.hom.app _ := by
              simp [Category.assoc, Functor.map_comp]
        _ = E.counitIso.inv.app _ ≫ E.functor.map (𝟙 _) ≫ E.counitIso.hom.app _ := by rw [hg]
        _ = 𝟙 _ := by simp
    obtain ⟨r, hr⟩ := hι_split
    let e : R := (r.hom (1 : R)).val
    have heI : e ∈ I := (r.hom (1 : R)).property
    have hTe : ∀ T : R, T ∈ I → T * e = T := by
      intro T hT
      have h1 := congrArg (fun f : ModuleCat.of R I ⟶ ModuleCat.of R I => (f.hom ⟨T, hT⟩).val) hr
      have h2 : (r.hom T).val = T * e := by
        have hsmul : r.hom (T • (1 : R)) = T • r.hom (1 : R) := map_smul r.hom T (1 : R)
        have hval := congrArg Subtype.val hsmul
        simpa [smul_eq_mul, mul_one, e] using hval
      exact h2.symm.trans (by simpa [ι] using h1)
    have hker_ne : ∃ v : H0, v ≠ 0 ∧ e v = 0 := by
      by_contra hall
      push Not at hall
      have hinj : Function.Injective e.toLinearMap := by
        intro u v huv
        by_contra hne
        have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
        have h0 : e (u - v) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr huv
        exact hall (u - v) hsub h0
      let _ : FiniteDimensional ℂ (LinearMap.range e.toLinearMap) := heI
      have hfin : FiniteDimensional ℂ H0 :=
        (LinearEquiv.ofInjective e.toLinearMap hinj).symm.finiteDimensional
      exact H0_not_finiteDimensional hfin
    obtain ⟨v, hv_ne, hev⟩ := hker_ne
    have hLvv_mem : L v v ∈ I := by
      change FiniteDimensional ℂ (LinearMap.range (L v v).toLinearMap)
      have hle : LinearMap.range (L v v).toLinearMap ≤ Submodule.span ℂ ({v} : Set H0) := by
        rintro _ ⟨z, rfl⟩
        change ⟪v, z⟫_ℂ • v ∈ Submodule.span ℂ ({v} : Set H0)
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact Submodule.finiteDimensional_of_le hle
    have heq := DFunLike.congr_fun (hTe (L v v) hLvv_mem) v
    change L v v (e v) = L v v v at heq
    rw [hev, map_zero, hL_apply] at heq
    have hvv_ne : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv_ne
    exact hv_ne ((smul_eq_zero.mp heq.symm).resolve_left hvv_ne)

end OMA.P_mo_177489

theorem OMA.solution : type_of% @OMA.S_mo_177489.main :=
  OMA.P_mo_177489.solution
