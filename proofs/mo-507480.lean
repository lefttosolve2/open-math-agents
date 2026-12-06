import OMAStatements.S_mo_507480

/-!
# Proof of MathOverflow 507480 (Exactness of inverse equivalence via kernel/cokernel preservation)

Given a short complex `S` in `C₂` whose image in `A₂` is short exact:
1. Fullness and faithfulness of `i₂` yield a limit kernel fork for `S.f` and
   a colimit cokernel cofork for `S.g` in `C₂`.
2. Equivalence `F.inverse : C₂ ⥤ C₁` transfers both universal properties to
   `T = S.map F.inverse` in `C₁`.
3. Kernel and cokernel preservation of `i₁` produces `IsLimit` on
   `KernelFork.ofι (T.map i₁).f` and `IsColimit` on `i₁.mapCocone (CokernelCofork.ofπ T.g)`,
   giving `Mono (T.map i₁).f`, `Exact (T.map i₁)`, and `Epi (T.map i₁).g` in `Abelian A₁`.
-/

namespace OMA.P_mo_507480

open CategoryTheory CategoryTheory.Limits

private noncomputable def reflectKernel {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (G : C ⥤ D) [G.Full] [G.Faithful]
    [G.Additive] {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} (w : f ≫ g = 0)
    (hlim : IsLimit (KernelFork.ofι (G.map f)
      (by rw [← G.map_comp, w, G.map_zero]))) :
    IsLimit (KernelFork.ofι f w) := by
  refine KernelFork.IsLimit.ofι _ _ (fun {Z} k hk => G.preimage (hlim.lift
    (KernelFork.ofι (G.map k) (by rw [← G.map_comp, hk, G.map_zero])))) ?_ ?_
  · intro Z k hk
    apply G.map_injective
    rw [G.map_comp, G.map_preimage]
    exact hlim.fac (KernelFork.ofι (G.map k) _) WalkingParallelPair.zero
  · intro Z k hk m hm
    apply G.map_injective
    rw [G.map_preimage]
    refine Fork.IsLimit.hom_ext hlim ?_
    exact ((G.map_comp m f).symm.trans (congrArg G.map hm)).trans
      (hlim.fac (KernelFork.ofι (G.map k) (by rw [← G.map_comp, hk, G.map_zero]))
        WalkingParallelPair.zero).symm

private noncomputable def reflectCokernel {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (G : C ⥤ D) [G.Full] [G.Faithful]
    [G.Additive] {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} (w : f ≫ g = 0)
    (hcol : IsColimit (CokernelCofork.ofπ (G.map g)
      (by rw [← G.map_comp, w, G.map_zero]))) :
    IsColimit (CokernelCofork.ofπ g w) := by
  refine CokernelCofork.IsColimit.ofπ _ _ (fun {Z} k hk => G.preimage (hcol.desc
    (CokernelCofork.ofπ (G.map k) (by rw [← G.map_comp, hk, G.map_zero])))) ?_ ?_
  · intro Z k hk
    apply G.map_injective
    rw [G.map_comp, G.map_preimage]
    exact hcol.fac (CokernelCofork.ofπ (G.map k) _) WalkingParallelPair.one
  · intro Z k hk m hm
    apply G.map_injective
    rw [G.map_preimage]
    refine Cofork.IsColimit.hom_ext hcol ?_
    exact ((G.map_comp g m).symm.trans (congrArg G.map hm)).trans
      (hcol.fac (CokernelCofork.ofπ (G.map k) (by rw [← G.map_comp, hk, G.map_zero]))
        WalkingParallelPair.one).symm

end OMA.P_mo_507480

open CategoryTheory CategoryTheory.Limits OMA.S_mo_507480 OMA.P_mo_507480

theorem OMA.solution : type_of% @OMA.S_mo_507480.main := by
  intro C₁ C₂ A₁ A₂ _ _ _ _ _ _ _ _ i₁ i₂ _ _ _ _ _ _ F _ _hF_ex hpresK hpresC S hS_ex
  have hK₂ : IsLimit (KernelFork.ofι (S.map i₂).f (S.map i₂).zero) := hS_ex.fIsKernel
  have hC₂ : IsColimit (CokernelCofork.ofπ (S.map i₂).g (S.map i₂).zero) := hS_ex.gIsCokernel
  have hK_C2 : IsLimit (KernelFork.ofι S.f S.zero) :=
    reflectKernel i₂ S.zero hK₂
  have hC_C2 : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    reflectCokernel i₂ S.zero hC₂
  let T : ShortComplex C₁ := S.map F.inverse
  have hK_C1 : IsLimit (KernelFork.ofι T.f T.zero) :=
    KernelFork.mapIsLimit (KernelFork.ofι S.f S.zero) hK_C2 F.inverse
  have hC_C1 : IsColimit (F.inverse.mapCocone (CokernelCofork.ofπ S.g S.zero)) :=
    isColimitOfPreserves F.inverse hC_C2
  have := hpresK T.g
  have := hpresC T.f
  have hK_A1 : IsLimit (KernelFork.ofι (T.map i₁).f (T.map i₁).zero) :=
    KernelFork.mapIsLimit (KernelFork.ofι T.f T.zero) hK_C1 i₁
  have hC_C1' : IsColimit (CokernelCofork.ofπ T.g T.zero) :=
    (CokernelCofork.isColimitMapCoconeEquiv (CokernelCofork.ofπ S.g S.zero) F.inverse).toFun
      hC_C1
  have hC_A1 : IsColimit (CokernelCofork.ofπ (T.map i₁).g (T.map i₁).zero) :=
    (CokernelCofork.isColimitMapCoconeEquiv (CokernelCofork.ofπ T.g T.zero) i₁).toFun
      (isColimitOfPreserves i₁ hC_C1')
  have hmono : Mono (T.map i₁).f := Fork.IsLimit.mono hK_A1
  have hepi : Epi (T.map i₁).g := Cofork.IsColimit.epi hC_A1
  have hex : (T.map i₁).Exact := ShortComplex.exact_of_f_is_kernel (T.map i₁) hK_A1
  exact ShortComplex.ShortExact.mk' hex hmono hepi
