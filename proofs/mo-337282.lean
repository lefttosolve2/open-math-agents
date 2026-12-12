import OMAStatements.S_mo_337282

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Preadditive
open OMA.S_mo_337282

universe w v u

namespace OMA.P_mo_337282

theorem pushout_shortExact {C : Type u} [Category.{v} C] [Abelian C]
    {S : ShortComplex C} (hS : S.ShortExact) {A : C} (f : S.X₁ ⟶ A) :
    (extension S f).ShortExact := by
  let T := extension S f
  haveI := hS.mono_f
  haveI := hS.epi_g
  have hl : pushout.inl S.f f ≫ T.g = S.g := pushout.inl_desc _ _ _
  haveI : Mono T.f := Abelian.mono_pushout_of_mono_f S.f f
  haveI : Epi T.g := epi_of_epi_fac hl
  refine ShortComplex.ShortExact.mk' (T.exact_of_g_is_cokernel ?_) inferInstance inferInstance
  apply CokernelCofork.IsColimit.ofπ' T.g T.zero
  intro B k hk
  have hleft : S.f ≫ (pushout.inl S.f f ≫ k) = 0 := by
    rw [← Category.assoc, pushout.condition, Category.assoc]
    exact (by rw [show pushout.inr S.f f ≫ k = 0 from hk, comp_zero])
  let s := CokernelCofork.ofπ _ hleft
  let l := hS.gIsCokernel.desc s
  have hfac : S.g ≫ l = pushout.inl S.f f ≫ k :=
    Cofork.IsColimit.π_desc hS.gIsCokernel
  refine ⟨l, pushout.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, hl, hfac]
  · rw [← Category.assoc, show pushout.inr S.f f ≫ T.g = 0 from T.zero,
      zero_comp]
    exact hk.symm

theorem scalar_ext {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {G A : C} (m : ℕ) (h : m • 𝟙 A = 0) (x : Ext.{w} G A 1) :
    (Ext.mk₀ (m • 𝟙 G)).comp x (zero_add 1) = 0 := by
  let F := (x.postcomp G (zero_add 1)).comp (Ext.addEquiv₀.symm.toAddMonoidHom)
  let H := (x.precomp A (add_zero 1)).comp (Ext.addEquiv₀.symm.toAddMonoidHom)
  change F (m • 𝟙 G) = 0
  rw [map_nsmul]
  change m • ((Ext.mk₀ (𝟙 G)).comp x (zero_add 1)) = 0
  rw [Ext.mk₀_id_comp]
  have hH : H (𝟙 A) = x := Ext.comp_mk₀_id x
  rw [← hH, ← map_nsmul, h, map_zero]

end OMA.P_mo_337282

theorem OMA.solution : type_of% @OMA.S_mo_337282.main := by
  intro C _ _ _ R _ p n hp K G A ρ i hz hs
  have hcast : ((p ^ n : ℕ) : R) = 0 := by simpa only [Nat.cast_pow] using hp
  have hA : (p ^ n) • 𝟙 A = 0 := by
    have h : ((p ^ n : ℕ) : End A) = 0 := by
      simpa only [map_natCast, map_zero] using congrArg ρ hcast
    exact (nsmul_one (p ^ n) : (p ^ n) • (1 : End A) = ((p ^ n : ℕ) : End A)).trans h
  have hG (f : G ⟶ A) : ((p ^ n) • 𝟙 G) ≫ f = 0 := by
    rw [nsmul_comp, Category.id_comp, ← Category.comp_id f, ← comp_nsmul, hA, comp_zero]
  haveI : Epi ((p ^ n) • 𝟙 G) := hs.epi_g
  have hf (f : G ⟶ A) : f = 0 := by
    apply (cancel_epi ((p ^ n) • 𝟙 G)).mp
    rw [hG, comp_zero]
  have hx := OMA.P_mo_337282.scalar_ext (G := G) (p ^ n) hA
  refine ⟨fun f => ⟨hG f, hf f⟩, hx, ?_⟩
  let S := ShortComplex.mk i ((p ^ n) • 𝟙 G) hz
  let hS : S.ShortExact := hs
  let d : (K ⟶ A) →+ Ext G A 1 :=
    (hS.extClass.precomp A (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have hd (f : K ⟶ A) : d f = hS.extClass.comp (Ext.mk₀ f) (add_zero 1) := rfl
  have hinj : Function.Injective d := by
    intro f g heq
    have hzero : d (f - g) = 0 := by rw [map_sub, heq, sub_self]
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS A (Ext.mk₀ (f - g))
      (add_zero 1) (by simpa only [hd] using hzero)
    rw [← Ext.mk₀_addEquiv₀_apply y, Ext.mk₀_comp_mk₀] at hy
    have hy' : i ≫ Ext.addEquiv₀ y = f - g := Ext.addEquiv₀.symm.injective hy
    rw [hf (Ext.addEquiv₀ y), comp_zero] at hy'
    exact sub_eq_zero.mp hy'.symm
  have hsurj : Function.Surjective d := by
    intro x
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS A x (hx x) (add_zero 1)
    exact ⟨Ext.addEquiv₀ y, by rw [hd, Ext.mk₀_addEquiv₀_apply, hy]⟩
  refine ⟨AddEquiv.ofBijective d ⟨hinj, hsurj⟩, fun f => ⟨hd f, ?_⟩⟩
  let ht := OMA.P_mo_337282.pushout_shortExact hS f
  refine ⟨ht, ?_⟩
  let φ : S ⟶ extension S f :=
    ShortComplex.homMk f (pushout.inl i f) (𝟙 G)
      (pushout.condition (f := i) (g := f)).symm
      (by exact (pushout.inl_desc _ _ _).trans (Category.comp_id _).symm)
  change ht.extClass = d f
  rw [hd]
  symm
  calc
    _ = (Ext.mk₀ (𝟙 G)).comp ht.extClass (zero_add 1) :=
      ShortComplex.ShortExact.extClass_naturality hS ht φ
    _ = _ := Ext.mk₀_id_comp _
