import OMAStatements.S_mo_337282
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace OMA.P337282

universe w v u r

theorem nsmul_comp' {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {X Y Z : C} {a b c : ℕ} (k : ℕ) (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) (h : a + b = c) :
    (k • α).comp β h = k • α.comp β h := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Ext.add_comp, ih, succ_nsmul]

theorem comp_nsmul' {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {X Y Z : C} {a b c : ℕ} (k : ℕ) (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) (h : a + b = c) :
    α.comp (k • β) h = k • α.comp β h := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Ext.comp_add, ih, succ_nsmul]

theorem mk₀_nsmul' {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {X Y : C} (k : ℕ) (f : X ⟶ Y) :
    Ext.mk₀.{w} (k • f) = k • Ext.mk₀.{w} f := by
  induction k with
  | zero => simp [Ext.mk₀_zero]
  | succ k ih => rw [succ_nsmul, Ext.mk₀_add, ih, succ_nsmul]

theorem helper {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
      {R : Type r} [CommRing R] (p n : ℕ) (hp : (p : R) ^ n = 0)
      (K G A : C) (φ : R →+* End A) (i : K ⟶ G)
      (hz : i ≫ ((p ^ n) • 𝟙 G) = 0)
      (hs : (ShortComplex.mk i ((p ^ n) • 𝟙 G) hz).ShortExact) :
      (∀ f : G ⟶ A, ((p ^ n) • 𝟙 G) ≫ f = 0 ∧ f = 0) ∧
      (∀ x : Abelian.Ext.{w} G A 1,
        (Ext.mk₀ ((p ^ n) • 𝟙 G)).comp x (zero_add 1) = 0) ∧
      ∃ δ : (K ⟶ A) ≃+ Abelian.Ext.{w} G A 1, ∀ f : K ⟶ A,
        δ f = hs.extClass.comp (Ext.mk₀ f) (add_zero 1) ∧
        ∃ ht : (OMA.S_mo_337282.extension (ShortComplex.mk i ((p ^ n) • 𝟙 G) hz) f).ShortExact,
          ht.extClass = δ f := by
  set S := ShortComplex.mk i ((p ^ n) • 𝟙 G) hz with hS
  have hA : (p ^ n) • 𝟙 A = 0 := by
    have h1 : φ ((p : R) ^ n) = 0 := by rw [hp, map_zero]
    have h2 : φ ((p : R) ^ n) = ((p ^ n : ℕ) : End A) := by
      rw [← Nat.cast_pow, map_natCast]
    rw [h2] at h1
    have h3 : ((p ^ n : ℕ) : End A) = (p ^ n) • 𝟙 A := by
      rw [← nsmul_one]; rfl
    rw [← h3]; exact h1
  have hepi : Epi ((p ^ n) • 𝟙 G) := hs.epi_g
  have part1 : ∀ f : G ⟶ A, ((p ^ n) • 𝟙 G) ≫ f = 0 ∧ f = 0 := by
    intro f
    have e : ((p ^ n) • 𝟙 G) ≫ f = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id f,
        ← Preadditive.comp_nsmul, hA, Limits.comp_zero]
    refine ⟨e, ?_⟩
    rw [← cancel_epi ((p ^ n) • 𝟙 G), e, Limits.comp_zero]
  have part2 : ∀ x : Abelian.Ext.{w} G A 1,
      (Ext.mk₀ ((p ^ n) • 𝟙 G)).comp x (zero_add 1) = 0 := by
    intro x
    rw [mk₀_nsmul', nsmul_comp', Ext.mk₀_id_comp]
    have : x.comp (Ext.mk₀ ((p ^ n) • 𝟙 A)) (add_zero 1) = 0 := by
      rw [hA, Ext.mk₀_zero, Ext.comp_zero]
    rw [mk₀_nsmul', comp_nsmul', Ext.comp_mk₀_id] at this
    exact this
  let dfun : (K ⟶ A) →+ Abelian.Ext.{w} G A 1 :=
    { toFun := fun f => hs.extClass.comp (Ext.mk₀ f) (add_zero 1)
      map_zero' := by simp [Ext.mk₀_zero]
      map_add' := fun f g => by rw [Ext.mk₀_add, Ext.comp_add] }
  have inj : Function.Injective dfun := by
    rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    intro f hf
    have hf' : hs.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 := hf
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hs A (Ext.mk₀ f) (add_zero 1) hf'
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective G A).2 x₂
    have : g = 0 := (part1 g).2
    subst this
    rw [Ext.mk₀_zero, Ext.comp_zero] at hx₂
    exact (Ext.mk₀_bijective K A).1 (by rw [← hx₂, Ext.mk₀_zero])
  have surj : Function.Surjective dfun := by
    intro x
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hs A x (part2 x) (add_zero 1)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective K A).2 x₁
    exact ⟨f, hx₁⟩
  refine ⟨part1, part2, AddEquiv.ofBijective dfun ⟨inj, surj⟩, fun f => ⟨rfl, ?_⟩⟩
  set T := OMA.S_mo_337282.extension S f with hT
  have hTg : Epi T.g := by
    have : pushout.inl S.f f ≫ T.g = S.g := pushout.inl_desc _ _ _
    have : Epi (pushout.inl S.f f ≫ T.g) := by rw [this]; infer_instance
    exact epi_of_epi (pushout.inl S.f f) T.g
  have hinl : pushout.inl S.f f ≫ T.g = S.g := pushout.inl_desc _ _ _
  have hinr : pushout.inr S.f f ≫ T.g = 0 := pushout.inr_desc _ _ _
  have hTf : Mono T.f := by
    have : Mono S.f := hs.mono_f
    show Mono (pushout.inr S.f f)
    infer_instance
  have hc : IsColimit (CokernelCofork.ofπ T.g T.zero) := by
    refine CokernelCofork.IsColimit.ofπ _ _
      (fun {W} h hh => hs.exact.desc (pushout.inl S.f f ≫ h) (by
        rw [← Category.assoc, pushout.condition, Category.assoc]
        change f ≫ T.f ≫ h = 0
        rw [hh, Limits.comp_zero]))
      (fun {W} h hh => ?_) (fun {W} h hh m hm => ?_)
    · apply pushout.hom_ext
      · rw [← Category.assoc, hinl, hs.exact.g_desc]
      · rw [← Category.assoc, hinr, Limits.zero_comp]
        exact hh.symm
    · rw [← cancel_epi T.g, hm]
      apply pushout.hom_ext
      · rw [← Category.assoc, hinl, hs.exact.g_desc]
      · rw [← Category.assoc, hinr, Limits.zero_comp]
        exact hh
  have ht : T.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel T hc) hTf hTg
  refine ⟨ht, ?_⟩
  let φ' : S ⟶ T := ShortComplex.Hom.mk f (pushout.inl S.f f) (𝟙 G)
    (pushout.condition).symm (by rw [Category.comp_id]; exact hinl)
  have key := ShortComplex.ShortExact.extClass_naturality hs ht φ'
  show ht.extClass = hs.extClass.comp (Ext.mk₀ f) (add_zero 1)
  rw [key]
  exact (Ext.mk₀_id_comp _).symm

end OMA.P337282

theorem OMA.solution : type_of% @OMA.S_mo_337282.main :=
  fun p n hp K G A φ i hz hs => OMA.P337282.helper p n hp K G A φ i hz hs
