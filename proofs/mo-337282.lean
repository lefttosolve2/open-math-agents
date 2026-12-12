import OMAStatements.S_mo_337282
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian OMA.S_mo_337282
universe w v u
namespace OMA.Messing
variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem pushed {S : ShortComplex C} (hs : S.ShortExact) {A : C}
    (f : S.X₁ ⟶ A) : (extension S f).ShortExact := by
  have hmS := hs.mono_f
  have heS := hs.epi_g
  have hmono : Mono (extension S f).f := by
    change Mono (pushout.inr S.f f)
    infer_instance
  refine ShortComplex.ShortExact.mk' ?_ hmono ?_
  · apply ShortComplex.exact_of_g_is_cokernel
    refine Cofork.IsColimit.mk' _ (fun s => ?_)
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hs.gIsCokernel
      (pushout.inl S.f f ≫ s.π) (by
        rw [pushout.condition_assoc]
        have h : pushout.inr S.f f ≫ s.π = 0 := s.condition.trans zero_comp
        rw [h, comp_zero])
    refine ⟨l, ?_, fun {m} hm => ?_⟩
    · change pushout.desc (f := S.f) (g := f) S.g 0 (by simp) ≫ l = s.π
      apply pushout.hom_ext
      · rw [pushout.inl_desc_assoc]
        exact hl
      · have h : pushout.inr S.f f ≫ s.π = 0 := s.condition.trans zero_comp
        rw [pushout.inr_desc_assoc, zero_comp, h]
    · apply (cancel_epi S.g).mp
      change pushout.desc (f := S.f) (g := f) S.g 0 (by simp) ≫ m = s.π at hm
      change S.g ≫ l = _ at hl
      rw [hl, ← hm]
      rw [pushout.inl_desc_assoc]
  · have h : pushout.inl S.f f ≫ (extension S f).g = S.g := by exact pushout.inl_desc _ _ _
    exact epi_of_epi_fac h

end OMA.Messing
open OMA.Messing

theorem OMA.solution : type_of% @OMA.S_mo_337282.main := by
  intro C cat ab extC R ring p n hp K G A ρ i hz hs
  let N := p ^ n
  let S := ShortComplex.mk i (N • 𝟙 G) hz
  have hA : N • 𝟙 A = 0 := by
    have h : (N : R) = 0 := by simpa [N] using hp
    have e : (N : End A) = 0 := by simpa using congrArg ρ h
    change N • (1 : End A) = 0
    simpa only [nsmul_eq_mul, mul_one] using e
  have hom (f : G ⟶ A) : (N • 𝟙 G) ≫ f = 0 ∧ f = 0 := by
    have e : (N • 𝟙 G) ≫ f = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id f,
        ← Preadditive.comp_nsmul, hA, comp_zero]
    have : Epi (N • 𝟙 G) := hs.epi_g
    exact ⟨e, (cancel_epi (N • 𝟙 G)).mp (by rw [e, comp_zero])⟩
  have kill (x : Abelian.Ext G A 1) :
      (Ext.mk₀ (N • 𝟙 G)).comp x (zero_add 1) = 0 := by
    let L := (x.postcomp G (zero_add 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
    let M := (x.precomp A (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
    have hL : L (𝟙 G) = x := Ext.mk₀_id_comp x
    have hM : M (𝟙 A) = x := Ext.comp_mk₀_id x
    change L (N • 𝟙 G) = 0
    rw [map_nsmul, hL, ← hM, ← map_nsmul, hA, map_zero]
  refine ⟨hom, kill, ?_⟩
  let d : (K ⟶ A) →+ Abelian.Ext G A 1 :=
    (hs.extClass.precomp A (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have ker (f : K ⟶ A) (h : d f = 0) : f = 0 := by
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hs A (Ext.mk₀ f) (add_zero 1) h
    have ey : y = 0 := by
      rw [← Ext.mk₀_addEquiv₀_apply y, (hom (Ext.addEquiv₀ y)).2, Ext.mk₀_zero]
    apply (Ext.mk₀_eq_zero_iff f).mp
    rw [← hy, ey]
    simp
  have inj : Function.Injective d := by
    intro f g h
    exact sub_eq_zero.mp (ker _ (by rw [map_sub, h, sub_self]))
  have surj : Function.Surjective d := by
    intro x
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hs A x (kill x) (add_zero 1)
    refine ⟨Ext.addEquiv₀ y, ?_⟩
    change hs.extClass.comp (Ext.mk₀ (Ext.addEquiv₀ y)) (add_zero 1) = x
    rw [Ext.mk₀_addEquiv₀_apply, hy]
  refine ⟨AddEquiv.ofBijective d ⟨inj, surj⟩, fun f => ⟨rfl, pushed hs f, ?_⟩⟩
  let φ : S ⟶ extension S f := ShortComplex.homMk f (pushout.inl S.f f) (𝟙 G)
    (pushout.condition.symm) (by rw [Category.comp_id]; exact pushout.inl_desc _ _ _)
  have e := hs.extClass_naturality (pushed hs f) φ
  change hs.extClass.comp (Ext.mk₀ f) (add_zero 1) =
    (Ext.mk₀ (𝟙 G)).comp (pushed hs f).extClass (zero_add 1) at e
  exact (e.trans (Ext.mk₀_id_comp (pushed hs f).extClass)).symm

